// Text macros (IEEE 1800-2023 22.5.1)
`define wordsize 8
`define var_nand(dly) nand #dly
`define D(x,y) initial $display("start", x , y, "end");
`define MACRO1(a=5,b="B",c) $display(a,,b,,c);
`define max(a,b) ((a) > (b) ? (a) : (b))
`define TOP(a,b) a + b
`define msg(x,y) `"x: `\`"y`\`"`"
`define append(f) f``_primary
`define HI Hello
`define LO "`HI, world"
`define multi(n) logic [`wordsize-1:0] n; \
  assign n = '0;    /* block comment
                       inside macro text */ \
  // the end
module macros;
  logic [1:`wordsize] data;
  `var_nand(2) g121 (q21, n10, n11);
  `D( "msg1" , "msg2" )
  `D(, "msg2 ")
  `MACRO1 ( , 2, 3 )
  `MACRO1 ( 1 , , 3 )
  assign n = `max(p+q, r+s);
  assign t = `TOP( `TOP(b,1), `TOP(42,a) );
  initial $display(`msg(left side,right side));
  wire `append(clock);
  initial $display("`HI, world", `LO);
  `multi(r)
  wire [7:0] pos = `__LINE__;
  wire nested = `max(`max({a, b}, c[1:0]), "x,y");
endmodule
