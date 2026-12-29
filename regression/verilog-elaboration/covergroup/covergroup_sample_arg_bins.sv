module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg with function sample(int x);
    coverpoint a { bins lo = {[0:x]}; }
  endgroup
endmodule
