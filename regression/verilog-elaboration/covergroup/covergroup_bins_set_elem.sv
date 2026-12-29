module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (string q[$]) @(posedge clk);
    coverpoint a { bins x[] = q; }
  endgroup
endmodule
