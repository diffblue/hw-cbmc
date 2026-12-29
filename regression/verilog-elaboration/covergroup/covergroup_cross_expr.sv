// 19.6: expressions cannot be used directly in a cross
module m;
  logic [3:0] a, b;
  covergroup cg;
    cb : coverpoint b;
    x : cross a + b, cb;
  endgroup
endmodule
