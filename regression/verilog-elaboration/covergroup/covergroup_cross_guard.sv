module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  event e;
  covergroup cg @(posedge clk);
    coverpoint a;
    coverpoint b;
    cross a, b iff (e);
  endgroup
endmodule
