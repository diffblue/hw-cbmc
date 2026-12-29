module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b { bins x = ca with (item > 2); }
  endgroup
endmodule
