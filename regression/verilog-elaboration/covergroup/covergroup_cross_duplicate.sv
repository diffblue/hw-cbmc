module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    x : coverpoint a;
    y : coverpoint b;
    x : cross x, y;
  endgroup
endmodule
