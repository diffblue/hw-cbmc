module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    x : cross ca, cb { bins y = z; }
  endgroup
endmodule
