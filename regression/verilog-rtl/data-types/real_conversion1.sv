module main(input clk, input [1:0] in);
  // scalars, and vectors with x, which becomes 0 (1800-2017 6.12.2)
  p0: assert property (@(posedge clk) in[0] |-> in[0] + 0.5 == 1.5);
  p1: assert property (@(posedge clk) $itor(in[0]) == in[0]);
  p2: assert property (@(posedge clk) (1'b1 ? 1'bx : 1.5) == 0);
  p3: assert property (@(posedge clk) 4'b1x0x + 0.0 == 8.0);
  p4: assert property (@(posedge clk) $itor(4'b1x0x) == 8.0);
  p5: assert property (@(posedge clk) $signed(in[0]) + 0.0 == (in[0] ? -1 : 0));
endmodule
