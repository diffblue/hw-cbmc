module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a { bins x = {1}; ignore_bins x = {2}; }
  endgroup
endmodule
