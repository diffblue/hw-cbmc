module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg with function sample(output int x);
    coverpoint a;
  endgroup
endmodule
