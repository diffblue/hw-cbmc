module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (real r) @(posedge clk);
    coverpoint a { bins x = (1 [* r] => 2); }
  endgroup
endmodule
