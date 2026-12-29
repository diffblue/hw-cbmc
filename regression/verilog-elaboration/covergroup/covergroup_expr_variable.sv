// 19.5: a variable in a covergroup_expression
module m;
  logic [3:0] a;
  int lim;
  covergroup cg;
    coverpoint a { bins lo = {[0:lim]}; }
  endgroup
endmodule
