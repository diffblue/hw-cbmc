module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a;
    cross a, c;
  endgroup
endmodule
