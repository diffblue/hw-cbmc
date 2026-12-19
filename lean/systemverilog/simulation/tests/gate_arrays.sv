// Arrays of gate and UDP instances (28.3.6): the driver and dffn examples of
// 28.3.6 and a delayed nand array whose terminals are split bit by bit.
module driver (in, out, en);
  input [3:0] in;
  output [3:0] out;
  input en;
  bufif0 ar[3:0] (out, in, en);
endmodule
primitive DFF (q, d, clk);
  output q; reg q;
  input d, clk;
  table
    0 r : ? : 0 ;
    1 r : ? : 1 ;
    ? f : ? : - ;
    * ? : ? : - ;
  endtable
endprimitive
module dffn (q, d, clk);
  parameter bits = 1;
  input [bits-1:0] d;
  output [bits-1:0] q;
  input clk;
  DFF dff[bits-1:0] (q, d, clk);
endmodule
module top;
  reg [3:0] in; reg en, clk;
  wire [3:0] out, q;
  wire [7:0] y;
  driver dr (in, out, en);
  dffn #(4) f (q, in, clk);
  nand #2 n[7:0] (y, {in, in}, 8'hF0);
  initial begin
    $monitor("%0t in=%b en=%b out=%b q=%b y=%b", $time, in, en, out, q, y);
    in = 4'b1010; en = 0; clk = 0;
    #5 en = 1; clk = 1;
    #5 in = 4'b0110; en = 0; clk = 0;
    #5 clk = 1;
  end
endmodule
