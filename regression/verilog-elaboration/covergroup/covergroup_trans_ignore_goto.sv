// 19.5.5: ignored transitions have a bounded length
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a { bins t = (1 => 2); ignore_bins i = (1 => 2 [-> 2]); }
  endgroup
endmodule
