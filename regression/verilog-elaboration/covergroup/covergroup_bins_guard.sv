module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  event e;
  covergroup cg @(posedge clk);
    coverpoint a { bins x = {1} iff (e); }
  endgroup
endmodule
