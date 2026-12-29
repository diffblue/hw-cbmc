module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    cc : coverpoint a;
    cross ca, cb { bins x = binsof(cc); }
  endgroup
endmodule
