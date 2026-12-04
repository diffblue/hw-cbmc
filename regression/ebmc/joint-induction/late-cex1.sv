module main(input clk);
  reg [2:0] c = 0;

  always @(posedge clk) c <= c + 1;

  // false, but only after 5 steps
  p1: assert property (@(posedge clk) c != 5);

  // true
  p2: assert property (@(posedge clk) c != 8);
endmodule
