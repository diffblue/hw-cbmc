// White space in macro text and actual arguments (22.5.1).  The white
// space separating the macro name (or the formals) from the text is not
// part of the text; trailing white space is, except for the newline
// that ends the definition and the blanks before a // comment that ends
// it.  Actual arguments and defaults are trimmed, as in the examples of
// 22.5.1 (`D( "msg1" , "msg2" )), so `P(\e ) pastes \e_s.  One blank
// before a final // comment is kept after an escaped identifier, which it
// terminates (5.6.1).  A block comment is removed; a blank replaces it
// only where it separates two tokens (5.4).
`define P(a) a``_s
`define S(a) `"a`"
`define SP1 sp1 
`define SP2   sp2	  
`define SP3 sp3   // comment
`define SP4 sp4 /* block */
`define CR sp5
`define BC a/**/b /* c */ c
`define ESC \e 
`define ESC2 \e2 // comment
`define NL sp6 \

module whitespace;
  wire `P(c ), `P( c), `P(`SP1), `P(`SP2), `P(`SP3), `P(`SP4), `P(`CR);
  initial $display(`S( a ), `S(`SP1), `S(`SP2), `S(`SP3), `S(`SP4), `S(`CR));
  initial $display(`S(  a   b  ), `S(a /* c */ b), `S(a/**/b), `S(`BC));
  wire `P(\e ), `P(`ESC), `P(`ESC2), `P(a \e );
  wire `P(`NL);
endmodule
