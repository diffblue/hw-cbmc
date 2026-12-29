module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @*;
    coverpoint a;
  endgroup
endmodule
