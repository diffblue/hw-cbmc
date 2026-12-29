module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg (int x) with function sample(int x);
    coverpoint a;
  endgroup
endmodule
