module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    option.at_most = 2;
    coverpoint a;
  endgroup
endmodule
