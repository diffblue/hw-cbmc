module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg (output int x) @(posedge clk);
    coverpoint a;
  endgroup
endmodule
