module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    type_option.weight = a;
    coverpoint a;
  endgroup
endmodule
