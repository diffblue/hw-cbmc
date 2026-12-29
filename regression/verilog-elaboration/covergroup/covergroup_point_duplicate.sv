module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    x : coverpoint a;
    x : coverpoint b;
  endgroup
endmodule
