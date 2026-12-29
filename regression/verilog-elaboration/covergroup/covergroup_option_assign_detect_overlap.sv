// 19.7: detect_overlap can only be set in the covergroup or coverpoint
// definition
module m;
  logic [3:0] a;
  covergroup cg;
    ca : coverpoint a;
  endgroup
  cg g = new;
  initial g.option.detect_overlap = 1;
endmodule
