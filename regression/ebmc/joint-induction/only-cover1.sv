module main(input clk);
  reg [1:0] c = 0;

  always @(posedge clk) c <= c + 1;

  p1: cover property (@(posedge clk) c == 3);
endmodule
