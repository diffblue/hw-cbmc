module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (string s) @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    cross ca, cb { bins x = binsof(ca) intersect {s}; }
  endgroup
endmodule
