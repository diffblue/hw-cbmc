// legal: a variable may be written by several procedural blocks, and
// different bits by separate continuous assignments
module top();
  int v;
  logic [1:0] w;
  assign w[0] = 1;
  assign w[1] = 0;
  initial v = 1;
  initial #1 v = 2;
  initial #2 $display("v=%d", v);
endmodule
