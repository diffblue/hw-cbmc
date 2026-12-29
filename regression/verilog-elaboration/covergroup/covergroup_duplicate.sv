module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a;
  endgroup
  covergroup cg @(posedge clk);
    coverpoint b;
  endgroup
endmodule
