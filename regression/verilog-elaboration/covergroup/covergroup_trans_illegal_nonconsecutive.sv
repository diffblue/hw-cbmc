// 19.5.6: illegal transitions have a bounded length
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a { bins t = (1 => 2); illegal_bins i = (1 [= 2] => 3); }
  endgroup
endmodule
