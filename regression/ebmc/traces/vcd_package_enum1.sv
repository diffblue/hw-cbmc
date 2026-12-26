// A package enum: the counterexample VCD must declare every identifier
// that has a value change, including the enum constants.
package p;
  typedef enum logic [1:0] { A = 2'd0, B = 2'd2 } e_t;
endpackage

module top(input clk, input logic [1:0] in);
  import p::*;
  e_t s;
  initial s = A;
  always @(posedge clk) s <= e_t'(in);
  assert property (@(posedge clk) s != B);
endmodule
