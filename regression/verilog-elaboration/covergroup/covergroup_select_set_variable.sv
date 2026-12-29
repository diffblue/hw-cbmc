// 19.6: identifiers in a cross are restricted as in coverpoints (19.5),
// also in a cross set expression (19.6.1.4)
module m;
  logic [3:0] a, b;
  int k;
  covergroup cg;
    x : cross a, b { bins y = '{ '{k, 0} } matches 1; }
  endgroup
endmodule
