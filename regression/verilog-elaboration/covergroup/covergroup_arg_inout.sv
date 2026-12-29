module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg (inout int x) @(posedge clk);
    coverpoint a;
  endgroup
endmodule
