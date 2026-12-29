// 19.7.1: strobe can only be set in the covergroup definition
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a;
  endgroup
  cg g = new;
  initial g.type_option.strobe = 1;
endmodule
