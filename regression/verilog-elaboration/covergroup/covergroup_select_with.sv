module m;
  logic clk;
  logic [3:0] a, b;
  covergroup cg (string s) @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    cross ca, cb { bins y = binsof(ca) with (s); }
  endgroup
endmodule
