// 19.7.1: strobe can only be set in the covergroup definition
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a;
  endgroup
  initial cg::type_option.strobe = 1;
endmodule
