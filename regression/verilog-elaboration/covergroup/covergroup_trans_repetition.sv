module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a { bins t = ([1:2] [3] => 4); }
  endgroup
endmodule
