module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (string s) @(posedge clk);
    coverpoint a { bins x = {s}; }
  endgroup
endmodule
