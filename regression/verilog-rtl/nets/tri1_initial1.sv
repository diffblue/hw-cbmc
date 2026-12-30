module main(input clk);
  tri1 t;
  reg r;
  initial r = t;
  always @(posedge clk) r <= r;
  p0: assert property (@(posedge clk) r == 1'b0);
  p1: assert property (@(posedge clk) t == 1'b1);
endmodule
