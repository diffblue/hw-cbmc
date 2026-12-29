module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg with function sample(int x);
    option.weight = x;
    coverpoint a;
  endgroup
endmodule
