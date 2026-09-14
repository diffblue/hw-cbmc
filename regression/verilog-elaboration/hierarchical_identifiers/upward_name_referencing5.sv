module p(input clk);
  wire [3:0] x = 5;
endmodule

module leaf(input clk);
  // `top' is the instance of p in the enclosing module mid, not the
  // top-level module: 1800-2017 23.8 looks for the first name in the
  // enclosing scopes, innermost first.
  a: assert property (@(posedge clk) top.x == 5);
  b: assert property (@(posedge clk) top.x == 9);
endmodule

module mid(input clk);
  p top(clk);
  leaf l(clk);
endmodule

module top(input clk);
  wire [3:0] x = 9;
  mid m(clk);
endmodule
