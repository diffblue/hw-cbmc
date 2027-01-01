// The assumption defines an input in terms of the state, and the two
// counters have different implementations of the same function.
module main(input clk, input [3:0] in);

  reg [3:0] a = 0, b = 0;

  always_ff @(posedge clk) a <= a + in + 1;
  always_ff @(posedge clk) b <= (in + 1) + b;

  m0: assume property (@(posedge clk) in == {a[0], 3'b001});
  p0: assert property (@(posedge clk) a == b);
  p1: assert property (@(posedge clk) a != 12);

endmodule
