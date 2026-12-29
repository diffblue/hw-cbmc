module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (logic [3:0] v) @(posedge clk);
    coverpoint a { bins x[] = v; }
  endgroup
endmodule
