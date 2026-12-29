// 19.7: an option is specified at most once in a covergroup definition
module m;
  logic [3:0] a;
  covergroup cg;
    option.weight = 1;
    type_option.weight = 2;
    option.weight = 2;
    coverpoint a;
  endgroup
endmodule
