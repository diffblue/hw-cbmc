module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    coverpoint a;
    coverpoint b;
    cross a, b { bins x = binsof(a); bins x = binsof(b); }
  endgroup
endmodule
