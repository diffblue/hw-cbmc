// 19.6: identifiers in a cross are restricted as in coverpoints (19.5)
module m;
  logic [3:0] a, b;
  int k;
  covergroup cg;
    x : cross a, b { bins s = x with (a + b > k); }
  endgroup
endmodule
