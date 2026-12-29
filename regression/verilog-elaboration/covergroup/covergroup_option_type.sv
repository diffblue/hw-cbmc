module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  event e;
  covergroup cg @(posedge clk);
    option.weight = e;
    coverpoint a;
  endgroup
endmodule
