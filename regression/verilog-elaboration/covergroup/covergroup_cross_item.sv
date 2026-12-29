module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a;
    coverpoint b;
    cross a, b { bin x = binsof(a); }
  endgroup
endmodule
