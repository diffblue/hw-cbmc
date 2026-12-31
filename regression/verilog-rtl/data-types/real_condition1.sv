module main(input clk, input [1:0] in);
  // A real is true if it is not 0.0 (1800-2017 11.4.7, 12.4).
  real r;
  always_comb r = in[0] ? 0.25 : -0.0;

  bit c1, c2;
  always_comb begin
    if(r) c1 = 1; else c1 = 0;
    // constant conditions
    if(0.5 - 0.25) c2 = 1; else c2 = 0;
  end

  p0: assert property (@(posedge clk) (r && 1'b1) == in[0]);
  p1: assert property (@(posedge clk) (r || in[1]) == |in);
  p2: assert property (@(posedge clk) !r == !in[0]);
  p3: assert property (@(posedge clk) (r ? 1 : 0) == in[0]);
  p4: assert property (@(posedge clk) c1 == in[0]);
  p5: assert property (@(posedge clk) c2);
  p6: assert property (@(posedge clk) (1'bx && r) === (in[0] ? 1'bx : 1'b0));
endmodule
