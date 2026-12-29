module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (string s) @(posedge clk);
    coverpoint a { bins x[] = {[0:7]} with (s); }
  endgroup
endmodule
