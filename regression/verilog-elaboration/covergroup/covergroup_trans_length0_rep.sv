// 19.5.2: a transition of length 0: a value that is repeated once
module m;
  logic [3:0] a;
  localparam int N = 1;
  covergroup cg;
    coverpoint a { bins t = (0 [* N]); }
  endgroup
endmodule
