// The bit v[0] is driven through an output port, the bit v[1] in main.
// The equality that ties v[0] to the port is a constraint on the current
// state, and must hold in the state that fails the property, too.
module sub(output wire [1:0] q, input c);
  assign q[0] = c;
endmodule

module main(input clk);
  reg [3:0] n = 0;
  always @(posedge clk) n <= n + 1;
  wire [1:0] v;
  assign v[1] = 0;
  sub s(v, n[0]);
  p0: assert property (@(posedge clk) v == n[0]);
endmodule
