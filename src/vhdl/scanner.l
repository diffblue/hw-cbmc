%option nounput
%option noinput
%option reentrant
%option noyywrap

%{
#include <util/pragma_wdeprecated_register.def>
#include <util/pragma_wsign_compare.def>
#include <util/pragma_wnull_conversion.def>

#ifdef _WIN32
#define YY_NO_UNISTD_H
static int isatty(int) { return 0; }
#endif

#include <util/dstring.h>

#define PARSER (*vhdl_parser_ptr)
#define YYSTYPE vhdl_parsert::yystypet
#define set_loc() PARSER.set_location(yyvhdllval, yyleng)

// Keep the first n characters of the match as the token and rescan the
// rest. YY_USER_ACTION has already advanced the column by the length of
// the whole match, so the column is moved back accordingly.
#define keep_prefix(n)                                                         \
  do                                                                           \
  {                                                                            \
    PARSER.set_column(PARSER.get_column() - (yyleng - (n)));                   \
    yyless(n);                                                                 \
  } while(0)

#include "vhdl_parser.h"
#include "vhdl_y.tab.h"

// The scanner is reentrant, and owned by the parser as a
// vhdl_scannert (see flex_interface.h). The input is read through
// the parser, which keeps track of the line and column, using the
// YY_INPUT macro of util/parser.h.
//
// The replacement characters of IEEE 1076-1987 13.10 (still in IEEE
// 1076-2008 15.10): % for the quotation marks of a string or bit string
// literal (with %% for a % inside), ! for | between choices, and : for
// both # of a based literal. They produce the same tokens as the
// characters they replace, and are accepted for --1076-1987 only;
// otherwise they are returned unchanged and are syntax errors.
%}

%x GRAMMAR
%s STRING
%x PERCENT_STRING
%s ESCAPED_IDENTIFIER

%%

<INITIAL>.|\n { BEGIN GRAMMAR; yyless(0); }

<GRAMMAR>{

"--".*\n|"--".* {
  // we actually collect comments!

  char *tmp=yytext+2;

  while(tmp[0]==' ' || tmp[0]=='\t')
    tmp++;

  char *tmp2=tmp;
  
  while(tmp2[0]!='\n' && tmp2[0]!=0)
    tmp2++;
  
  PARSER.comments.push_back(std::string(tmp, 0, tmp2-tmp));
}                                                

"=>"            { set_loc(); return TOK_ARROW; }
"**"            { set_loc(); return TOK_DOUBLE_STAR; }
":="            { set_loc(); return TOK_ASSIGN; }
"/="            { set_loc(); return TOK_NE; }
">="            { set_loc(); return TOK_GE; }
"<="            { set_loc(); return TOK_LE; }
"<<"            { set_loc(); return TOK_LEFT_LABEL_BRACKET; }
">>"            { set_loc(); return TOK_RIGHT_LABEL_BRACKET; }
"<>"            { set_loc(); return TOK_BOX; }
"??"            { set_loc(); return TOK_CONDITION; }

[ \n\r\t] { /* eat */ }

"ABS"           { set_loc(); return TOK_ABS; }
"ACCESS"        { set_loc(); return TOK_ACCESS; }
"AFTER"         { set_loc(); return TOK_AFTER; }
"ALIAS"         { set_loc(); return TOK_ALIAS; }
"ALL"           { set_loc(); return TOK_ALL; }
"AND"           { set_loc(); return TOK_AND; }
"ARCHITECTURE"  { set_loc(); return TOK_ARCHITECTURE; }
"ARRAY"         { set_loc(); return TOK_ARRAY; }
"ASSERT"        { set_loc(); return TOK_ASSERT; }
"ATTRIBUTE"     { set_loc(); return TOK_ATTRIBUTE; }
"BEGIN"         { set_loc(); return TOK_BEGIN; }
"BLOCK"         { set_loc(); return TOK_BLOCK; }
"BODY"          { set_loc(); return TOK_BODY; }
"BUFFER"        { set_loc(); return TOK_BUFFER; }
"BUS"           { set_loc(); return TOK_BUS; }
"CASE"          { set_loc(); return TOK_CASE; }
"COMPONENT"     { set_loc(); return TOK_COMPONENT; }
"CONFIGURATION" { set_loc(); return TOK_CONFIGURATION; }
"CONSTANT"      { set_loc(); return TOK_CONSTANT; }
"CONTEXT"       { set_loc(); return TOK_CONTEXT; }
"DISCONNECT"    { set_loc(); return TOK_DISCONNECT; }
"DOWNTO"        { set_loc(); return TOK_DOWNTO; }
"ELSE"          { set_loc(); return TOK_ELSE; }
"ELSIF"         { set_loc(); return TOK_ELSIF; }
"END"           { set_loc(); return TOK_END; }
"ENTITY"        { set_loc(); return TOK_ENTITY; }
"EXIT"          { set_loc(); return TOK_EXIT; }
"FILE"          { set_loc(); return TOK_FILE; }
"FOR"           { set_loc(); return TOK_FOR; }
"FUNCTION"      { set_loc(); return TOK_FUNCTION; }
"GENERATE"      { set_loc(); return TOK_GENERATE; }
"GENERIC"       { set_loc(); return TOK_GENERIC; }
"GROUP"         { set_loc(); return TOK_GROUP; }
"GUARDED"       { set_loc(); return TOK_GUARDED; }
"IF"            { set_loc(); return TOK_IF; }
"IMPURE"        { set_loc(); return TOK_IMPURE; }
"IN"            { set_loc(); return TOK_IN; }
"INERTIAL"      { set_loc(); return TOK_INERTIAL; }
"INOUT"         { set_loc(); return TOK_INOUT; }
"IS"            { set_loc(); return TOK_IS; }
"LABEL"         { set_loc(); return TOK_LABEL; }
"LIBRARY"       { set_loc(); return TOK_LIBRARY; }
"LINKAGE"       { set_loc(); return TOK_LINKAGE; }
"LITERAL"       { set_loc(); return TOK_LITERAL; }
"LOOP"          { set_loc(); return TOK_LOOP; }
"MAP"           { set_loc(); return TOK_MAP; }
"MOD"           { set_loc(); return TOK_MOD; }
"NAND"          { set_loc(); return TOK_NAND; }
"NEW"           { set_loc(); return TOK_NEW; }
"NEXT"          { set_loc(); return TOK_NEXT; }
"NOR"           { set_loc(); return TOK_NOR; }
"NOT"           { set_loc(); return TOK_NOT; }
"NULL"          { set_loc(); return TOK_NULL; }
"OF"            { set_loc(); return TOK_OF; }
"ON"            { set_loc(); return TOK_ON; }
"OPEN"          { set_loc(); return TOK_OPEN; }
"OR"            { set_loc(); return TOK_OR; }
"OTHERS"        { set_loc(); return TOK_OTHERS; }
"OUT"           { set_loc(); return TOK_OUT; }
"PACKAGE"       { set_loc(); return TOK_PACKAGE; }
"PORT"          { set_loc(); return TOK_PORT; }
"POSTPONED"     { set_loc(); return TOK_POSTPONED; }
"PROCEDURE"     { set_loc(); return TOK_PROCEDURE; }
"PROCESS"       { set_loc(); return TOK_PROCESS; }
"PROTECTED"     { set_loc(); return TOK_PROTECTED; }
"PURE"          { set_loc(); return TOK_PURE; }
"RANGE"         { set_loc(); return TOK_RANGE; }
"RECORD"        { set_loc(); return TOK_RECORD; }
"REGISTER"      { set_loc(); return TOK_REGISTER; }
"REJECT"        { set_loc(); return TOK_REJECT; }
"REM"           { set_loc(); return TOK_REM; }
"REPORT"        { set_loc(); return TOK_REPORT; }
"RETURN"        { set_loc(); return TOK_RETURN; }
"ROL"           { set_loc(); return TOK_ROL; }
"ROR"           { set_loc(); return TOK_ROR; }
"SELECT"        { set_loc(); return TOK_SELECT; }
"SEVERITY"      { set_loc(); return TOK_SEVERITY; }
"SHARED"        { set_loc(); return TOK_SHARED; }
"SIGNAL"        { set_loc(); return TOK_SIGNAL; }
"SLA"           { set_loc(); return TOK_SLA; }
"SLL"           { set_loc(); return TOK_SLL; }
"SRA"           { set_loc(); return TOK_SRA; }
"SRL"           { set_loc(); return TOK_SRL; }
"SUBTYPE"       { set_loc(); return TOK_SUBTYPE; }
"THEN"          { set_loc(); return TOK_THEN; }
"TO"            { set_loc(); return TOK_TO; }
"TRANSPORT"     { set_loc(); return TOK_TRANSPORT; }
"TYPE"          { set_loc(); return TOK_TYPE; }
"UNAFFECTED"    { set_loc(); return TOK_UNAFFECTED; }
"UNITS"         { set_loc(); return TOK_UNITS; }
"UNTIL"         { set_loc(); return TOK_UNTIL; }
"USE"           { set_loc(); return TOK_USE; }
"VARIABLE"      { set_loc(); return TOK_VARIABLE; }
"WAIT"          { set_loc(); return TOK_WAIT; }
"WHEN"          { set_loc(); return TOK_WHEN; }
"WHILE"         { set_loc(); return TOK_WHILE; }
"WITH"          { set_loc(); return TOK_WITH; }
"XNOR"          { set_loc(); return TOK_XNOR; }
"XOR"           { set_loc(); return TOK_XOR; }

\" { 
  set_loc();
  PARSER.scanner_buffer.clear();
  BEGIN(STRING);
}

[bBoOxX]\"[ \!#-~]*\" {
  set_loc();
  yyvhdllval.text=yytext;
  return TOK_BIT_STRING;
}

"%" {
  // string literal delimited by % (IEEE 1076-1987 13.10)
  set_loc();

  if(PARSER.standard != vhdl_standardt::VHDL87)
    return yytext[0];

  PARSER.scanner_buffer.clear();
  BEGIN(PERCENT_STRING);
}

[bBoOxX]"%"[ \!#$&-~]*"%" {
  // bit string literal delimited by % (IEEE 1076-1987 13.10)
  if(PARSER.standard != vhdl_standardt::VHDL87)
  {
    // the base specifier is an identifier; the % is rescanned
    keep_prefix(1);
    set_loc();
    yyvhdllval.text=yytext;
    return TOK_IDENTIFIER;
  }

  set_loc();
  std::string text = yytext;
  text[1] = '"';
  text.back() = '"';
  yyvhdllval.text = text;
  return TOK_BIT_STRING;
}

"!" {
  // ! for | between choices (IEEE 1076-1987 13.10)
  set_loc();

  if(PARSER.standard != vhdl_standardt::VHDL87)
    return yytext[0];

  return '|';
}

\'.\' { 
  // A tick following an identifier or a closing parenthesis is
  // an attribute or qualified expression, not a character literal
  // (IEEE 1076-2008 15.6).
  if(PARSER.last_token == TOK_IDENTIFIER || PARSER.last_token == ')')
  {
    yyless(1);
    set_loc();
    return '\'';
  }

  set_loc();
  yyvhdllval.text=std::string(yytext, 1, 1);
  return TOK_CHAR;
}

[0-9](_?[0-9])*#[0-9a-fA-F](_?[0-9a-fA-F])*(\.[0-9a-fA-F](_?[0-9a-fA-F])*)?#([eE][+-]?[0-9](_?[0-9])*)? {
  // based literal, IEEE 1076-2008 15.5.3
  set_loc();
  yyvhdllval.text=yytext;
  return TOK_BASED_INTEGER;
}

[0-9](_?[0-9])*:[0-9a-fA-F](_?[0-9a-fA-F])*(\.[0-9a-fA-F](_?[0-9a-fA-F])*)?:([eE][+-]?[0-9](_?[0-9])*)? {
  // based literal with : for both # (IEEE 1076-1987 13.10); the
  // second : is what tells it from a decimal literal followed by a
  // colon, e.g. in a declaration
  std::string text = yytext;

  if(PARSER.standard != vhdl_standardt::VHDL87)
  {
    // the leading digits are a decimal literal; the rest is rescanned
    keep_prefix(static_cast<int>(text.find(':')));
    set_loc();
    yyvhdllval.text=yytext;
    return TOK_NATURAL;
  }

  set_loc();
  for(auto &ch : text)
    if(ch == ':')
      ch = '#';
  yyvhdllval.text = text;
  return TOK_BASED_INTEGER;
}

[a-zA-Z](_?[a-zA-Z0-9])* {
  set_loc();
  yyvhdllval.text=yytext;
  return TOK_IDENTIFIER;
} 

\\ { 
  BEGIN(ESCAPED_IDENTIFIER);
  set_loc();
  PARSER.scanner_buffer.clear();
}

[0-9](_?[0-9])*\.[0-9](_?[0-9])*([eE][+-]?[0-9](_?[0-9])*)? {
  // decimal literal with a point, IEEE 1076-2008 15.5.2
  set_loc();
  yyvhdllval.text=yytext;
  return TOK_REAL;
}

[0-9](_?[0-9])*([eE]\+?[0-9](_?[0-9])*)? {
  // decimal literal without a point, IEEE 1076-2008 15.5.2
  set_loc();
  yyvhdllval.text=yytext;
  return TOK_NATURAL;
}

. { set_loc(); return yytext[0]; }

} // end of <GRAMMAR>

<STRING>{
\"\" {
  // escaped double quote
  PARSER.scanner_buffer+='\\';
}
\" {
  // end of string
  yyvhdllval.text=PARSER.scanner_buffer;
  BEGIN(GRAMMAR);
  return TOK_STRING;
}
. { PARSER.scanner_buffer+=yytext[0]; }
}

<PERCENT_STRING>{
"%%" {
  // a doubled % stands for one % (IEEE 1076-1987 13.10)
  PARSER.scanner_buffer+='%';
}
"%" {
  // end of string
  yyvhdllval.text=PARSER.scanner_buffer;
  BEGIN(GRAMMAR);
  return TOK_STRING;
}
\" {
  // not allowed in a string literal delimited by %; the parser
  // reports the syntax error
  BEGIN(GRAMMAR);
  return yytext[0];
}
. { PARSER.scanner_buffer+=yytext[0]; }
}

<ESCAPED_IDENTIFIER>{
\\\\ {
  // escaped backslash
  PARSER.scanner_buffer+='\\';
}
\\ { 
  // end of escaped identifier
  PARSER.scanner_buffer+='\\';
  yyvhdllval.text=PARSER.scanner_buffer;
  BEGIN(GRAMMAR);
  return TOK_IDENTIFIER;
}
. { PARSER.scanner_buffer+=yytext[0]; }
} // end of <ESCAPED_IDENTIFIER>

%%

#include <verilog/flex_interface.inc>

