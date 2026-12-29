module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a;
    coverpoint b;
    x : cross a, b;
    y : cross a, x;
  endgroup
endmodule
