module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a { wildcard bins d = default sequence; }
  endgroup
endmodule
