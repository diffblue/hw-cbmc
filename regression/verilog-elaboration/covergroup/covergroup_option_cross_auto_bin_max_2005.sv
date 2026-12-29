// cross_auto_bin_max is an option of 1800-2005 only; it is not supported
`begin_keywords "1800-2005"
module m;
  logic [3:0] a, b;
  covergroup cg;
    cross a, b { option.cross_auto_bin_max = 10; }
  endgroup
endmodule
`end_keywords
