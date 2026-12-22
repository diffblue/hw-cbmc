%option nounput
%option noinput
%option reentrant
%option noyywrap
%option 8bit

%{
#include <util/pragma_wdeprecated_register.def>
#include <util/pragma_wsign_compare.def>
#include <util/pragma_wnull_conversion.def>

#ifdef _WIN32
#define YY_NO_UNISTD_H
static int isatty(int) { return 0; }
#endif

#include <ebmc/ebmc_error.h>

#include "tla_parse_tree.h"
#include "tla_scanner.h"

#include <cctype>
#include <cstring>
#include <sstream>

#define FLEX_PREFIX yytla
#include <verilog/flex_interface.h>

namespace
{
/// The state of the scanner, reached via yyget_extra.
class tla_flex_scannert : public FLEX_CLASS_NAME
{
public:
  tla_flex_scannert(
    std::istream &_in,
    const std::string &_file,
    bool _in_module,
    unsigned _line,
    unsigned _column)
    : FLEX_CLASS_NAME(_in),
      file(_file),
      in_module(_in_module),
      skip_prologue(_in_module),
      line(_line),
      column(_column)
  {
  }

  const std::string &file;
  const bool in_module;

  /// Set until the text before the module header has been skipped
  bool skip_prologue;

  /// The position after the current token
  unsigned line, column;

  /// The position of the current token
  unsigned token_line = 0, token_column = 0;

  std::vector<tla_tokent> tokens;
  std::string pending_annotation;

  // block comments, which nest
  unsigned comment_depth = 0;
  unsigned comment_line = 0, comment_column = 0;
  std::string comment;

  /// Called for each match, before the action.
  void start_token(const char *text, std::size_t length)
  {
    token_line = line;
    token_column = column;
    advance(text, length);
  }

  /// Called after yyless, which shortens the current match.
  void shorten_token(const char *text, std::size_t length)
  {
    line = token_line;
    column = token_column;
    advance(text, length);
  }

  void advance(const char *text, std::size_t length)
  {
    for(std::size_t i = 0; i < length; i++)
    {
      if(text[i] == '\n')
      {
        line++;
        column = 1;
      }
      // UTF-8 continuation bytes do not occupy a column
      else if((static_cast<unsigned char>(text[i]) & 0xc0) != 0x80)
        column++;
    }
  }

  void add(tla_tokent::kindt kind, std::string text)
  {
    add(kind, std::move(text), token_line, token_column);
  }

  void add(
    tla_tokent::kindt kind,
    std::string text,
    unsigned token_line,
    unsigned token_column)
  {
    tla_tokent token{kind, std::move(text), token_line, token_column};
    token.annotation = std::move(pending_annotation);
    pending_annotation.clear();
    tokens.push_back(std::move(token));
  }

  [[noreturn]] void
  error(const std::string &message, unsigned error_line, unsigned error_column)
  {
    throw ebmc_errort{}
        .with_location(tla_location(file, error_line, error_column))
        .with_exit_code(1)
      << message;
  }

  [[noreturn]] void error(const std::string &message)
  {
    error(message, token_line, token_column);
  }

  void annotation_in_comment(const char *text, std::size_t length);
  void identifier(const char *text, std::size_t length);
  void string_literal(const char *text, std::size_t length);
  bool radix_number(const char *text, std::size_t length);
  void backslash_operator(std::string);
};

tla_flex_scannert &scanner_state(void *extra)
{
  return static_cast<tla_flex_scannert &>(FLEX_CLASS_NAME::from_extra(extra));
}
} // namespace

#define SCANNER scanner_state(yyget_extra(yyscanner))

// The scanner is reentrant; its "extra" data is the flex_interface
// wrapper, reached via yyget_extra.
#undef YY_INPUT
#define YY_INPUT(buf, result, max_size)                          \
  {                                                              \
    result = FLEX_CLASS_NAME::from_extra(yyget_extra(yyscanner)) \
               .yy_input(buf, max_size);                         \
  }

#define YY_USER_ACTION SCANNER.start_token(yytext, yyleng);

// yyless, keeping the position up to date
#define LESS(n)                        \
  do                                   \
  {                                    \
    yyless(n);                         \
    SCANNER.shorten_token(yytext, yyleng);   \
  } while(false)

#define ADD_OP(text) SCANNER.add(tla_tokent::kindt::OP, text)
#define ADD_KEYWORD SCANNER.add(tla_tokent::kindt::KEYWORD, std::string(yytext, yyleng))
%}

%x PROLOGUE
%x COMMENT

%%

%{
  // Text before the module header is skipped.
  if(SCANNER.skip_prologue)
  {
    SCANNER.skip_prologue = false;
    BEGIN PROLOGUE;
  }
%}

<PROLOGUE>"----"-*[ \t]*"MODULE" {
                  // put back what follows the dashes
                  std::size_t dashes = 0;
                  while(yytext[dashes] == '-')
                    dashes++;
                  LESS(dashes);
                  BEGIN INITIAL;
                  SCANNER.add(tla_tokent::kindt::DASHES, "----");
                }
<PROLOGUE>[^-]+ ;
<PROLOGUE>"-"+  ;
<PROLOGUE><<EOF>> {
                  SCANNER.error("no `---- MODULE' header found", SCANNER.line, SCANNER.column);
                }

[ \t\n\r\f]+    ;

"\\*"[^\n]*     { SCANNER.annotation_in_comment(yytext, yyleng); }

"(*"            {
                  BEGIN COMMENT;
                  SCANNER.comment_depth = 1;
                  SCANNER.comment_line = SCANNER.token_line;
                  SCANNER.comment_column = SCANNER.token_column;
                  SCANNER.comment.assign(yytext, yyleng);
                }
<COMMENT>"(*"   { SCANNER.comment_depth++; SCANNER.comment.append(yytext, yyleng); }
<COMMENT>"*)"   {
                  SCANNER.comment.append(yytext, yyleng);
                  if(--SCANNER.comment_depth == 0)
                  {
                    BEGIN INITIAL;
                    SCANNER.annotation_in_comment(SCANNER.comment.data(), SCANNER.comment.size());
                  }
                }
<COMMENT>[^(*]+ { SCANNER.comment.append(yytext, yyleng); }
<COMMENT>"("|"*" { SCANNER.comment.append(yytext, yyleng); }
<COMMENT><<EOF>> {
                  SCANNER.error("unterminated comment", SCANNER.comment_line,
                    SCANNER.comment_column);
                }

"----"-*        { SCANNER.add(tla_tokent::kindt::DASHES, "----"); }
"===="=*        {
                  if(SCANNER.in_module)
                  {
                    SCANNER.add(tla_tokent::kindt::MODULE_END, "====");
                    // the rest of the file is ignored
                    yyterminate();
                  }
                  else
                  {
                    LESS(2);
                    ADD_OP("==");
                  }
                }

\"([^"\\\n]|\\.)*(\"|\\)? { SCANNER.string_literal(yytext, yyleng); }

  /* proof steps and step names, e.g., <1>, <2>3., <*>, <+> */
"<"([0-9]+|"*"|"+")">"[A-Za-z0-9_]*"."* {
                  SCANNER.add(tla_tokent::kindt::PROOF_STEP,
                    std::string(yytext, yyleng));
                }

[0-9]+          { SCANNER.add(tla_tokent::kindt::NUMBER, std::string(yytext, yyleng)); }
[0-9]+"."[0-9]+ { SCANNER.add(tla_tokent::kindt::NUMBER, std::string(yytext, yyleng)); }
  /* identifiers may start with digits, e.g., 1st */
[0-9]+[A-Za-z_][A-Za-z0-9_]* {
                  SCANNER.add(tla_tokent::kindt::IDENT, std::string(yytext, yyleng));
                }

"ASSUME"        |
"ASSUMPTION"    |
"AXIOM"         |
"BOOLEAN"       |
"CASE"          |
"CHOOSE"        |
"CONSTANT"      |
"CONSTANTS"     |
"DOMAIN"        |
"ELSE"          |
"ENABLED"       |
"EXCEPT"        |
"EXTENDS"       |
"FALSE"         |
"IF"            |
"IN"            |
"INSTANCE"      |
"LET"           |
"LOCAL"         |
"MODULE"        |
"OTHER"         |
"STRING"        |
"SUBSET"        |
"THEN"          |
"THEOREM"       |
"TRUE"          |
"UNCHANGED"     |
"UNION"         |
"VARIABLE"      |
"VARIABLES"     |
"WITH"          |
"LAMBDA"        |
"RECURSIVE"     |
"LEMMA"         |
"PROPOSITION"   |
"COROLLARY"     |
"PROOF"         |
"BY"            |
"OBVIOUS"       |
"OMITTED"       |
"QED"           |
"USE"           |
"HIDE"          |
"DEF"           |
"DEFS"          |
"DEFINE"        |
"HAVE"          |
"PICK"          |
"PROVE"         |
"SUFFICES"      |
"TAKE"          |
"WITNESS"       |
"NEW"           |
"ACTION"        |
"STATE"         |
"TEMPORAL"      |
"ONLY"          { ADD_KEYWORD; }

[A-Za-z][A-Za-z0-9_]* |
"_"[A-Za-z0-9_][A-Za-z0-9_]* { SCANNER.identifier(yytext, yyleng); }

"\\/"           { ADD_OP("\\/"); }
"\\"[A-Za-z][A-Za-z0-9]* {
                  // \b, \o and \h numbers
                  if(!SCANNER.radix_number(yytext + 1, yyleng - 1))
                  {
                    std::size_t letters = 1;
                    while(isalpha(static_cast<unsigned char>(yytext[letters])))
                      letters++;
                    LESS(letters);
                    SCANNER.backslash_operator(std::string(yytext, yyleng));
                  }
                }
"\\"            { ADD_OP("\\"); /* set difference */ }

"\xe2\x88\xa7"  { ADD_OP("/\\"); }
"\xe2\x88\xa8"  { ADD_OP("\\/"); }
"\xc2\xac"      { ADD_OP("~"); }
"\xe2\x88\x88"  { ADD_OP("\\in"); }
"\xe2\x88\x89"  { ADD_OP("\\notin"); }
"\xe2\x87\x92"  { ADD_OP("=>"); }
"\xe2\x89\x9c"  { ADD_OP("=="); }
"\xe2\x89\xa0"  { ADD_OP("#"); }
"\xe2\x89\xa4"  { ADD_OP("<="); }
"\xe2\x89\xa5"  { ADD_OP(">="); }
"\xe2\x88\x80"  { ADD_OP("\\A"); }
"\xe2\x88\x83"  { ADD_OP("\\E"); }
"\xe2\x88\xaa"  { ADD_OP("\\cup"); }
"\xe2\x88\xa9"  { ADD_OP("\\cap"); }
"\xe2\x8a\x86"  { ADD_OP("\\subseteq"); }
"\xe2\x8a\x82"  { ADD_OP("\\subset"); }
"\xe2\x96\xa1"  { ADD_OP("[]"); }
"\xe2\x97\x87"  { ADD_OP("<>"); }
"\xe2\x9f\xa8"  { ADD_OP("<<"); }
"\xe2\x9f\xa9"  { ADD_OP(">>"); }
"\xe2\x80\xb2"  { ADD_OP("'"); }
"\xc3\x97"      { ADD_OP("\\X"); }
"\xe2\x86\xa6"  { ADD_OP("|->"); }
"\xe2\x86\x92"  { ADD_OP("->"); }
"\xe2\x87\x94"  { ADD_OP("<=>"); }
"\xe2\x89\xa1"  { ADD_OP("<=>"); }
"\xe2\x89\x85"  { ADD_OP("\\cong"); }
"\xe2\x86\x9d"  { ADD_OP("~>"); }
"\xe2\x88\x98"  { ADD_OP("\\circ"); }
"\xe2\x88\x96"  { ADD_OP("\\"); }
"\xe2\x80\xa5"  { ADD_OP(".."); }
"\xe2\x86\x90"  { ADD_OP("<-"); }
"\xe2\x8a\xa2"  { ADD_OP("|-"); }
"\xe2\x8a\xa8"  { ADD_OP("|="); }
"\xe2\x8a\xa3"  { ADD_OP("-|"); }
"\xe2\xab\xa4"  { ADD_OP("=|"); }
"\xe2\x8a\x87"  { ADD_OP("\\supseteq"); }
"\xe2\x8a\x83"  { ADD_OP("\\supset"); }
"\xe2\x8a\x8f"  { ADD_OP("\\sqsubset"); }
"\xe2\x8a\x91"  { ADD_OP("\\sqsubseteq"); }
"\xe2\x8a\x90"  { ADD_OP("\\sqsupset"); }
"\xe2\x8a\x92"  { ADD_OP("\\sqsupseteq"); }
"\xe2\x8a\x93"  { ADD_OP("\\sqcap"); }
"\xe2\x8a\x94"  { ADD_OP("\\sqcup"); }
"\xe2\x8a\x8e"  { ADD_OP("\\uplus"); }
"\xe2\x89\x80"  { ADD_OP("\\wr"); }
"\xe2\x88\x9d"  { ADD_OP("\\propto"); }
"\xe2\x89\xaa"  { ADD_OP("\\ll"); }
"\xe2\x89\xab"  { ADD_OP("\\gg"); }
"\xe2\x89\xba"  { ADD_OP("\\prec"); }
"\xe2\x89\xbc"  { ADD_OP("\\preceq"); }
"\xe2\x89\xbb"  { ADD_OP("\\succ"); }
"\xe2\x89\xbd"  { ADD_OP("\\succeq"); }
"\xe2\x88\xbc"  { ADD_OP("\\sim"); }
"\xe2\x89\x83"  { ADD_OP("\\simeq"); }
"\xe2\x89\x88"  { ADD_OP("\\approx"); }
"\xe2\x89\x8d"  { ADD_OP("\\asymp"); }
"\xe2\x89\x90"  { ADD_OP("\\doteq"); }
"\xe2\x8a\x95"  { ADD_OP("\\oplus"); }
"\xe2\x8a\x96"  { ADD_OP("\\ominus"); }
"\xe2\x8a\x99"  { ADD_OP("\\odot"); }
"\xe2\x8a\x97"  { ADD_OP("\\otimes"); }
"\xe2\x8a\x98"  { ADD_OP("\\oslash"); }
"\xe2\x80\xa2"  { ADD_OP("\\bullet"); }
"\xe2\x8b\x86"  { ADD_OP("\\star"); }
"\xe2\x97\xaf"  { ADD_OP("\\bigcirc"); }
"\xe2\x8b\x85"  { ADD_OP("\\cdot"); }
"\xe2\x87\xb8"  { ADD_OP("-+->"); }
"\xe2\x80\xa6"  { ADD_OP("..."); }
"\xe2\x88\xb7"  { ADD_OP("::"); }
"\xe2\x89\x94"  { ADD_OP(":="); }
"\xe2\xa9\xb4"  { ADD_OP("::="); }
"\xe2\x9f\xbc"  { ADD_OP("|->"); }
"\xe2\x84\x95"  { SCANNER.add(tla_tokent::kindt::IDENT, "Nat"); }
"\xe2\x84\xa4"  { SCANNER.add(tla_tokent::kindt::IDENT, "Int"); }
"\xe2\x84\x9d"  { SCANNER.add(tla_tokent::kindt::IDENT, "Real"); }
[\xc0-\xdf][\x80-\xbf] |
[\xe0-\xef][\x80-\xbf][\x80-\xbf] |
[\xf0-\xf7][\x80-\xbf][\x80-\xbf][\x80-\xbf] {
                  SCANNER.error(
                    "unexpected character `" + std::string(yytext, yyleng) +
                    "'");
                }
[\x80-\xff]     { SCANNER.error("unexpected character"); }

"=<"            { ADD_OP("<="); }
"/="            { ADD_OP("#"); }
"-+->"          |
"<=>"           |
"|->"           |
"..."           |
"::="           |
"(+)"           |
"(-)"           |
"(.)"           |
"(/)"           |
"(\\X)"         |
"=>"            |
"<="            |
">="            |
"<<"            |
">>"            |
"<>"            |
"[]"            |
"/\\"           |
"->"            |
"=="            |
"~>"            |
".."            |
":="            |
"::"            |
":>"            |
"<:"            |
"@@"            |
"^+"            |
"^*"            |
"^#"            |
"++"            |
"--"            |
"**"            |
"//"            |
"^^"            |
"||"            |
"&&"            |
"|-"            |
"|="            |
"-|"            |
"=|"            |
"%%"            |
"$$"            |
"??"            |
"!!"            |
"##"            |
[-=<>+*/^%~'()\[\]{},:.!@|&$?_;#] {
                  ADD_OP(std::string(yytext, yyleng));
                }

.               {
                  SCANNER.error(
                    std::string("unexpected character `") + yytext[0] + "'");
                }

%%

#include <verilog/flex_interface.inc>

namespace
{
void tla_flex_scannert::annotation_in_comment(
  const char *text,
  std::size_t length)
{
  static const std::string tag = "@type:";
  const std::string comment_text(text, length);
  auto p = comment_text.find(tag);
  if(p == std::string::npos)
    return;
  p += tag.size();
  auto q = comment_text.find(';', p);
  if(q == std::string::npos)
    q = comment_text.size();
  std::string result;
  for(std::size_t i = p; i < q; i++)
  {
    char ch = comment_text[i];
    result += (ch == '\n' || ch == '\r' || ch == '\t') ? ' ' : ch;
  }
  auto first = result.find_first_not_of(' ');
  auto last = result.find_last_not_of(' ');
  if(first == std::string::npos)
    pending_annotation.clear();
  else
    pending_annotation = result.substr(first, last - first + 1);
}

void tla_flex_scannert::identifier(const char *text, std::size_t length)
{
  if(
    length >= 3 && (text[0] == 'W' || text[0] == 'S') && text[1] == 'F' &&
    text[2] == '_')
  {
    // WF_vars is WF_ followed by the subscript vars
    add(tla_tokent::kindt::KEYWORD, std::string(text, 3));
    if(length > 3)
      add(
        tla_tokent::kindt::IDENT,
        std::string(text + 3, length - 3),
        token_line,
        token_column + 3);
  }
  else
    add(tla_tokent::kindt::IDENT, std::string(text, length));
}

void tla_flex_scannert::string_literal(const char *text, std::size_t length)
{
  // The match is the opening quote, the characters and escapes, and
  // the closing quote or a backslash without escaped character, if any.
  std::string value;
  unsigned c = token_column + 1;
  for(std::size_t i = 1; i < length; i++)
  {
    char ch = text[i];
    if(ch == '"')
    {
      add(tla_tokent::kindt::STRING, std::move(value));
      return;
    }
    if(ch == '\\')
    {
      char e = i + 1 < length ? text[i + 1] : '\0';
      switch(e)
      {
      case '"':
      case '\\':
        value += e;
        break;
      case 'n':
        value += '\n';
        break;
      case 't':
        value += '\t';
        break;
      case 'r':
        value += '\r';
        break;
      case 'f':
        value += '\f';
        break;
      default:
        error("invalid escape sequence in string", token_line, c);
      }
      i++;
      c += 2;
    }
    else
    {
      value += ch;
      if((static_cast<unsigned char>(ch) & 0xc0) != 0x80)
        c++;
    }
  }
  error("unterminated string");
}

bool tla_flex_scannert::radix_number(const char *word, std::size_t length)
{
  auto all_digits = [word, length](const char *digits)
  {
    if(length < 2)
      return false;
    for(std::size_t i = 1; i < length; i++)
      if(std::strchr(digits, word[i]) == nullptr)
        return false;
    return true;
  };

  unsigned radix = 0;
  if((word[0] == 'b' || word[0] == 'B') && all_digits("01"))
    radix = 2;
  else if((word[0] == 'o' || word[0] == 'O') && all_digits("01234567"))
    radix = 8;
  else if(
    (word[0] == 'h' || word[0] == 'H') && all_digits("0123456789abcdefABCDEF"))
    radix = 16;
  else
    return false;

  // convert to decimal digits, using a simple big-number routine
  std::vector<unsigned> dec{0};
  for(std::size_t i = 1; i < length; i++)
  {
    char d = word[i];
    unsigned v = isdigit(static_cast<unsigned char>(d))
                   ? unsigned(d - '0')
                   : unsigned(tolower(d) - 'a' + 10);
    unsigned carry = v;
    for(auto &x : dec)
    {
      unsigned long long t = (unsigned long long)x * radix + carry;
      x = t % 10;
      carry = unsigned(t / 10);
    }
    while(carry != 0)
    {
      dec.push_back(carry % 10);
      carry /= 10;
    }
  }
  std::string result;
  for(auto it = dec.rbegin(); it != dec.rend(); it++)
    result += char('0' + *it);
  add(tla_tokent::kindt::NUMBER, std::move(result));
  return true;
}

void tla_flex_scannert::backslash_operator(std::string word)
{
  static const std::vector<std::pair<std::string, std::string>> synonyms = {
    {"\\land", "/\\"},
    {"\\lor", "\\/"},
    {"\\lnot", "~"},
    {"\\neg", "~"},
    {"\\union", "\\cup"},
    {"\\intersect", "\\cap"},
    {"\\leq", "<="},
    {"\\geq", ">="},
    {"\\times", "\\X"},
    {"\\exists", "\\E"},
    {"\\forall", "\\A"},
    {"\\equiv", "<=>"},
    {"\\o", "\\circ"},
  };

  for(const auto &s : synonyms)
    if(s.first == word)
    {
      word = s.second;
      break;
    }

  add(tla_tokent::kindt::OP, std::move(word));
}

std::vector<tla_tokent> tla_scan_text(
  const std::string &text,
  const std::string &file,
  bool in_module,
  unsigned line,
  unsigned column)
{
  std::istringstream in(text);
  tla_flex_scannert scanner(in, file, in_module, line, column);
  scanner.lex();
  scanner.tokens.push_back(tla_tokent{
    tla_tokent::kindt::END_OF_FILE,
    "end of file",
    scanner.line,
    scanner.column});
  return std::move(scanner.tokens);
}
} // namespace

std::vector<tla_tokent>
tla_scan(const std::string &text, const std::string &file)
{
  return tla_scan_text(text, file, true, 1, 1);
}

std::vector<tla_tokent> tla_scan_expression(
  const std::string &text,
  const std::string &file,
  unsigned line,
  unsigned column)
{
  return tla_scan_text(text, file, false, line, column);
}
