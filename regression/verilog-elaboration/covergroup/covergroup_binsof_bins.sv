module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    ca : coverpoint a { bins lo = {[0:7]}; }
    cb : coverpoint b;
    cross ca, cb { bins x = binsof(ca.hi); }
  endgroup
endmodule
