// An initializer in a generate block uses the names of the block.
module main(input clk);
  if(1) begin : g
    localparam P = 3;
    enum { GA, GB } e = GB;
    int x = P;
  end
  p0: assert property (@(posedge clk) g.e == 1);
  p1: assert property (@(posedge clk) g.x == 3);
endmodule
