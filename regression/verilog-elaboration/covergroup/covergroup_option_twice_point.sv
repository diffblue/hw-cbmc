// 19.7: an option is specified at most once in a coverpoint
module m;
  logic [3:0] a;
  covergroup cg;
    option.at_least = 1;
    coverpoint a { option.at_least = 2; option.at_least = 3; }
  endgroup
endmodule
