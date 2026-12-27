/*******************************************************************\

Module: Verilog Preprocessor Unit Tests

Author: Daniel Kroening, dkr@amazon.com

\*******************************************************************/

#include <util/message.h>

#include <testing-utils/use_catch.h>
#include <verilog/verilog_preprocessor.h>

#include <list>
#include <sstream>

/// Run the Verilog preprocessor on the given source, and return the
/// preprocessed output. The preprocessor emits `line directives relative
/// to the given file name; we use a fixed name so the expected output is
/// stable. These tests deliberately avoid `include/+incdir+, which depend
/// on the file system and are covered by the regression suite instead.
/// As in the front-end, a file name ending in .sv selects SystemVerilog.
static std::string preprocess(
  const std::string &source,
  const std::string &file_name = "test.v",
  const std::list<std::string> &initial_defines = {})
{
  std::istringstream in(source);
  std::ostringstream out;
  null_message_handlert message_handler;
  const std::list<std::string> include_paths;

  const bool is_sv = file_name.size() >= 3 &&
                     file_name.compare(file_name.size() - 3, 3, ".sv") == 0;
  const auto standard =
    is_sv ? verilog_standardt::SV2023 : verilog_standardt::V2005;

  verilog_preprocessort preprocessor(
    in,
    out,
    message_handler,
    file_name,
    include_paths,
    initial_defines,
    standard);

  preprocessor.preprocessor();

  return out.str();
}

/// Returns the line number that the parser assigns to the first output
/// line that contains the given marker, taking the `line directives
/// in the preprocessed output into account. Returns 0 if the marker is
/// not found.
static unsigned
parser_line_of(const std::string &out, const std::string &marker)
{
  std::istringstream in(out);
  std::string line;
  unsigned line_no = 1;

  while(std::getline(in, line))
  {
    if(line.rfind("`line ", 0) == 0)
    {
      // `line N "file" level -- the next line is line N
      line_no = std::stoul(line.substr(6));
      continue;
    }

    if(line.find(marker) != std::string::npos)
      return line_no;

    line_no++;
  }

  return 0;
}

SCENARIO("Verilog preprocessor `define")
{
  GIVEN("object-like and function-like macros")
  {
    auto out = preprocess(
      "`define basic\n"
      "`basic\n"
      "`define with_value value\n"
      "`with_value\n"
      "`define uses_previous `with_value\n"
      "`uses_previous\n"
      "`define with_parameter(a, b, c) a-b-c\n"
      "`with_parameter(x, y, z)\n"
      "`with_parameter(x, y, `with_value)\n"
      "`with_parameter (moo, foo, bar)\n"
      "`define no_parameter (1+2)\n"
      "`no_parameter\n",
      "define1.v");

    THEN("the macros are expanded")
    {
      REQUIRE(
        out ==
        "`line 1 \"define1.v\" 0\n"
        "\n"
        "\n"
        "\n"
        "value\n"
        "\n"
        "value\n"
        "\n"
        "x-y-z\n"
        "x-y-value\n"
        "moo-foo-bar\n"
        "\n"
        "(1+2)\n");
    }
  }
}

SCENARIO("Verilog preprocessor multi-line `define")
{
  GIVEN("a macro whose body spans multiple lines via backslash")
  {
    auto out = preprocess(
      "`define foo A \\\n"
      "B \\\n"
      "C\n"
      "`foo\n",
      "multi-line-define1.v");

    THEN("the line breaks are preserved in the expansion")
    {
      REQUIRE(
        out ==
        "`line 1 \"multi-line-define1.v\" 0\n"
        "\n"
        "`line 4 \"multi-line-define1.v\" 0\n"
        "A \n"
        "B \n"
        "C\n"
        "`line 5 \"multi-line-define1.v\" 0\n");
    }
  }

  GIVEN("a multi-line macro body that contains a single-line comment")
  {
    auto out = preprocess(
      "// The \"BAR2\" is part of the define\n"
      "`define FOO BAR1 \\\n"
      "  // comment \\\n"
      "  BAR2\n"
      "\n"
      "`FOO\n",
      "define-with-comment1.v");

    THEN("the body after the comment continuation is retained")
    {
      REQUIRE(
        out ==
        "`line 1 \"define-with-comment1.v\" 0\n"
        "\n"
        "\n"
        "`line 5 \"define-with-comment1.v\" 0\n"
        "\n"
        "BAR1 \n"
        "  \n"
        "  BAR2\n"
        "`line 7 \"define-with-comment1.v\" 0\n");
    }
  }
}

SCENARIO("Verilog preprocessor macro default parameters")
{
  GIVEN("function-like macros with default parameter values")
  {
    // Per IEEE 1800-2017 22.5.1, `define M(A, B=x) makes B default to x
    // when the actual argument is omitted or empty. Defaults may contain
    // commas nested in (), [] or {}.
    auto out = preprocess(
      "`define M(A, B=x) A+B\n"
      "`M(a, b)\n"
      "`M(a)\n"
      "`M(a, )\n"
      "`define N(A=1, B=2, C=3) A-B-C\n"
      "`N()\n"
      "`N(9)\n"
      "`N(9, 8)\n"
      "`N(9, 8, 7)\n"
      "`define P(A, B={1,2}) A-B\n"
      "`P(p)\n"
      "`P(p, {3,4})\n",
      "macro_default_param1.sv");

    THEN("omitted or empty arguments fall back to the default")
    {
      REQUIRE(
        out ==
        "`line 1 \"macro_default_param1.sv\" 0\n"
        "\n"
        "a+b\n"
        "a+x\n"
        "a+x\n"
        "\n"
        "1-2-3\n"
        "9-2-3\n"
        "9-8-3\n"
        "9-8-7\n"
        "\n"
        "p-{1,2}\n"
        "p-{3,4}\n");
    }
  }
}

SCENARIO("Verilog preprocessor double backtick")
{
  GIVEN("a `` token paste following a macro")
  {
    auto out = preprocess(
      "`define something foobar\n"
      "`something``_else\n",
      "double_backtick1.sv");

    THEN("the macro and the trailing text are pasted together")
    {
      REQUIRE(
        out ==
        "`line 1 \"double_backtick1.sv\" 0\n"
        "\n"
        "foobar_else\n");
    }
  }
}

SCENARIO("Verilog preprocessor `ifdef/`elsif/`else")
{
  GIVEN("an `ifdef whose condition is defined, with a trailing `elsif")
  {
    auto out = preprocess(
      "`define X 1\n"
      "`ifdef X\n"
      "IFDEF\n"
      "`elsif Y\n"
      "ELSIF\n"
      "`endif",
      "elsif1.v");

    THEN("only the `ifdef branch is emitted")
    {
      REQUIRE(out.find("IFDEF") != std::string::npos);
      REQUIRE(out.find("ELSIF") == std::string::npos);
    }
  }

  GIVEN("an `ifdef whose condition is undefined but an `elsif matches")
  {
    auto out = preprocess(
      "`define Y 1\n"
      "`ifdef X\n"
      "`elsif Y\n"
      "ELSIF\n"
      "`endif",
      "elsif2.v");

    THEN("only the `elsif branch is emitted")
    {
      REQUIRE(out.find("ELSIF") != std::string::npos);
      REQUIRE(out.find("IFDEF") == std::string::npos);
    }
  }

  GIVEN("a chain where the first branch matches via a command-line define")
  {
    // `ifdef A matches (A defined via -D), so only BRANCH_A is emitted,
    // and neither the later `elsif branches nor the `else are emitted.
    auto out = preprocess(
      "`ifdef A\n"
      "BRANCH_A\n"
      "`elsif B\n"
      "BRANCH_B\n"
      "`elsif C\n"
      "BRANCH_C\n"
      "`else\n"
      "BRANCH_ELSE\n"
      "`endif",
      "elsif3.v",
      {"A"});

    THEN("only the matched branch is emitted")
    {
      REQUIRE(out.find("BRANCH_A") != std::string::npos);
      REQUIRE(out.find("BRANCH_B") == std::string::npos);
      REQUIRE(out.find("BRANCH_C") == std::string::npos);
      REQUIRE(out.find("BRANCH_ELSE") == std::string::npos);
    }
  }
}

SCENARIO("Verilog preprocessor inline nested `ifdef")
{
  GIVEN("a nested `ifdef on the same line as a FALSE enclosing `ifdef")
  {
    // Both conditionals are closed by the two `endif on the same line, so
    // the conditional nesting returns to depth zero and the code that
    // follows the block must be emitted.
    auto out = preprocess(
      "`ifdef NOT_DEFINED `ifdef ALSO_NOT_DEFINED `endif `endif\n"
      "module main;\n"
      "endmodule",
      "nested_ifdef1.sv");

    THEN("the trailing code is emitted")
    {
      REQUIRE(out.find("module main;") != std::string::npos);
      REQUIRE(out.find("endmodule") != std::string::npos);
    }
  }
}

SCENARIO("Verilog preprocessor `undefineall")
{
  GIVEN("macros that are removed by `undefineall")
  {
    auto out = preprocess(
      "`define FOO 123\n"
      "`define BAR 456\n"
      "`undefineall\n"
      "`ifdef FOO\n"
      "FAIL\n"
      "`else\n"
      "PASS\n"
      "`endif",
      "undefineall1.sv");

    THEN("the previously defined macro is no longer defined")
    {
      REQUIRE(out.find("PASS") != std::string::npos);
      REQUIRE(out.find("FAIL") == std::string::npos);
    }
  }
}

SCENARIO("Verilog preprocessor `__FILE__ and `__LINE__")
{
  GIVEN("a source that references `__FILE__ and `__LINE__")
  {
    auto out = preprocess(
      "module main;\n"
      "\n"
      "  initial $display(\"Internal error: null handle at %s, line %d.\",\n"
      "    `__FILE__, `__LINE__);\n"
      "\n"
      "endmodule",
      "file1.sv");

    THEN("they expand to the file name and line number")
    {
      REQUIRE(out.find("\"file1.sv\", 4);") != std::string::npos);
    }
  }
}

SCENARIO("Verilog preprocessor command-line defines")
{
  GIVEN("defines passed as initial defines")
  {
    auto out = preprocess(
      "`ifdef SOMETHING\n"
      "A\n"
      "`endif\n"
      "`ifdef OTHER\n"
      "B\n"
      "`endif\n"
      "`ELSE",
      "cmdline_define1.v",
      {"SOMETHING", "ELSE=foo"});

    THEN("the defined branch is emitted and the macro is expanded")
    {
      REQUIRE(out.find("A") != std::string::npos);
      REQUIRE(out.find("foo") != std::string::npos);
      REQUIRE(out.find("B") == std::string::npos);
    }
  }
}

SCENARIO("Verilog preprocessor error handling")
{
  GIVEN("an unknown preprocessor directive")
  {
    THEN("the preprocessor throws")
    {
      // The command-line front-end catches this and exits with code 1.
      REQUIRE_THROWS(preprocess("`something", "unknown_directive.v"));
    }
  }

  GIVEN("SystemVerilog preprocessor features in a Verilog file")
  {
    THEN("the preprocessor throws")
    {
      REQUIRE_THROWS(preprocess("`__FILE__", "file2.v"));
      REQUIRE_THROWS(preprocess("`__LINE__", "line2.v"));
      REQUIRE_THROWS(preprocess("`undefineall", "undefineall2.v"));
      REQUIRE_THROWS(preprocess("`define P(x) x``_y\n`P(a)", "paste2.v"));
      REQUIRE_THROWS(preprocess("`define S(x) `\"x`\"", "stringify2.v"));
      REQUIRE_THROWS(preprocess("a``b", "paste3.v"));
    }
  }
}

SCENARIO("Verilog preprocessor line numbers")
{
  GIVEN("a multi-line comment")
  {
    auto out = preprocess(
      "a\n"
      "/* x\n"
      "y\n"
      "z */ b\n"
      "c\n",
      "line_comment.v");

    THEN("the tokens after the comment keep their line numbers")
    {
      REQUIRE(parser_line_of(out, "a") == 1);
      REQUIRE(parser_line_of(out, "b") == 4);
      REQUIRE(parser_line_of(out, "c") == 5);
    }
  }

  GIVEN("a multi-line `define and a multi-line expansion")
  {
    auto out = preprocess(
      "`define M(x) x \\\n"
      "+ x\n"
      "`M(1)\n"
      "d\n",
      "line_define.v");

    THEN("the tokens after the define and the expansion keep their lines")
    {
      REQUIRE(parser_line_of(out, "1 ") == 3);
      REQUIRE(parser_line_of(out, "d") == 4);
    }
  }

  GIVEN("a macro call with arguments that span lines")
  {
    auto out = preprocess(
      "`define F(a, b) a b\n"
      "h `F(1,\n"
      "2)\n"
      "i\n",
      "line_macro_arguments.v");

    THEN("the tokens after the call keep their line numbers")
    {
      REQUIRE(parser_line_of(out, "h") == 2);
      REQUIRE(parser_line_of(out, "i") == 4);
    }
  }

  GIVEN("an inactive `ifdef branch with a multi-line string literal")
  {
    auto out = preprocess(
      "`ifdef U\n"
      "x = \"a\\\n"
      "b\";\n"
      "`else\n"
      "k\n"
      "`endif\n"
      "l\n",
      "line_ifdef.v");

    THEN("the tokens after the inactive branch keep their line numbers")
    {
      REQUIRE(parser_line_of(out, "k") == 5);
      REQUIRE(parser_line_of(out, "l") == 7);
    }
  }

  GIVEN("a string literal with a line continuation")
  {
    auto out = preprocess(
      "x = \"a\\\n"
      "b\";\n"
      "f\n",
      "line_string.v");

    THEN("the tokens after the literal keep their line numbers")
    {
      REQUIRE(parser_line_of(out, "f") == 3);
    }
  }

  GIVEN("triple-quoted string literals that span lines")
  {
    auto out = preprocess(
      "x = \"\"\"a\n"
      "b\n"
      "c\"\"\";\n"
      "g `__LINE__\n"
      "y = \"\"\"a\\\n"
      "b\"\"\";\n"
      "j\n",
      "line_triple_string.sv");

    THEN("the tokens after the literals keep their line numbers")
    {
      REQUIRE(parser_line_of(out, "g 4") == 4);
      REQUIRE(parser_line_of(out, "j") == 7);
    }
  }
}
