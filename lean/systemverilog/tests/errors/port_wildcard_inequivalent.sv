// 23.3.2.4: a wildcard port connection needs equivalent types
module child(input logic clk, output bit [7:0] q);
endmodule
module top;
  logic clk;
  logic [7:0] q;
  child c(.*);
endmodule
