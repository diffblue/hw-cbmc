module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup c1 @(posedge clk);
    coverpoint a;
  endgroup
  covergroup c2 @(posedge clk);
    coverpoint a;
  endgroup
  c1 g1 = new;
  c2 g2;
  initial g2 = g1;
endmodule
