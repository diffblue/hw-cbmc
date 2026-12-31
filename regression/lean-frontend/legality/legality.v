// Verilog designs that are close to illegal ones that the
// type checker rejects (see regression/verilog-elaboration).
module sub(a, b, q, z);
  input a;
  input b;
  wire b;
  output q;
  reg q;
  inout z;
  wire z;
  always @* q = a;
endmodule

module init(output reg q = 1'b0);
endmodule

module main(input i, output o);
  wire w, z, q;
  assign w = i;
  assign o = w;
  sub s(i, w, q, z);
  init t(z);
endmodule
