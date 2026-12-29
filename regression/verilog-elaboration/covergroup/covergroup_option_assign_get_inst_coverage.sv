// 19.7: get_inst_coverage can only be set in the covergroup definition
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a;
  endgroup
  cg g = new;
  initial g.option.get_inst_coverage = 1;
endmodule
