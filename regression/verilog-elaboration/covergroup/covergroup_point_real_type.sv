// 19.5: a coverpoint specifies an integral expression, also if a data
// type is given for the coverpoint
module m;
  real r;
  covergroup cg;
    int x : coverpoint r;
  endgroup
endmodule
