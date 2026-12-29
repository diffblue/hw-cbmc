// 19.5.2: a transition of length 0
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a { bins t = (1 => 2), ([0:1]); }
  endgroup
endmodule
