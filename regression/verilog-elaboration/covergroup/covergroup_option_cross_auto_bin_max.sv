// 1800-2017 has no option cross_auto_bin_max (19.7, Table 19-1; 19.10)
module m;
  logic [3:0] a, b;
  covergroup cg;
    option.cross_auto_bin_max = 10;
    cross a, b;
  endgroup
endmodule
