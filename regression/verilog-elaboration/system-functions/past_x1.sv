module main(input clk);

  logic [3:0] x;
  initial x = 0;
  always_ff @(posedge clk) x <= x;

  // $past of a value with x (1800-2017 16.9.3)
  p0: assert property (@(posedge clk) ##1 $past(4'b10x1) === 4'b10x1);
  p1: assert property (@(posedge clk) ##1 x === $past(4'b10x1));

endmodule
