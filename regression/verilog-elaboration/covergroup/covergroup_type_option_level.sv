module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a { type_option.strobe = 1; }
  endgroup
endmodule
