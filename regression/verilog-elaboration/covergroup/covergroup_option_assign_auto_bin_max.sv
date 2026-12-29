// 19.7: auto_bin_max can only be set in the covergroup or coverpoint
// definition
module m;
  logic [3:0] a;
  covergroup cg;
    ca : coverpoint a;
  endgroup
  cg g = new;
  initial g.ca.option.auto_bin_max = 4;
endmodule
