module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (real r) @(posedge clk);
    coverpoint a { bins x[r] = {[0:7]}; }
  endgroup
endmodule
