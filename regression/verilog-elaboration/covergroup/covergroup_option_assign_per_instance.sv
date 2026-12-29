// 19.7: per_instance can only be set in the covergroup definition
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a;
  endgroup
  cg g = new;
  initial g.option.per_instance = 1;
endmodule
