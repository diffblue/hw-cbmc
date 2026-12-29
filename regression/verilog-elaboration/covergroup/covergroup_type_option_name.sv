module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    type_option.at_least = 2;
    coverpoint a;
  endgroup
endmodule
