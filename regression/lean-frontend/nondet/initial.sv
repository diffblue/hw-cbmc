// Initial values that are not constants constrain the initial state.
module main(input clk, input [3:0] i);
  const logic [3:0] c = i;
  logic [3:0] q, r, x = 4'b1x0x;
  bit [3:0] b = 4'b1x0x;
  initial begin q = i + 1; q[0] = 1; r = q; end
  always @(posedge clk) q <= q;

  initial p0: assert (c == i);
  initial p1: assert (q[3:1] == 3'((i + 4'd1) >> 1) && q[0] && r == q);
  p2: assert property (@(posedge clk) ##1 c == $past(c));
  p3: assert property (@(posedge clk) c == i);
  p4: assert property (@(posedge clk) x[3] && !x[1]);
  p5: assert property (@(posedge clk) !x[2]);
  p6: assert property (@(posedge clk) b == 4'b1000);
  p7: assert property (@(posedge clk) r == q);
endmodule
