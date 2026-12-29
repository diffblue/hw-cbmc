module leaf(input clk);
  // A reference by the name of an enclosing module that is not the
  // top-level module (1800-2017 23.8).
  a: assert property (@(posedge clk) mid.y == 7);
  b: assert property (@(posedge clk) mid.y == 0);
endmodule

module mid(input clk);
  wire [3:0] y = 7;
  leaf l(clk);
endmodule

module top(input clk);
  mid m(clk);
endmodule
