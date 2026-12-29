// 19.7.1: a type option is specified at most once in a cross
module m;
  logic [3:0] a, b;
  covergroup cg;
    cross a, b { type_option.goal = 2; option.goal = 3; type_option.goal = 3; }
  endgroup
endmodule
