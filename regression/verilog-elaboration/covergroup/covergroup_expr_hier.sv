// 19.5: a hierarchical name in a covergroup_expression is not a constant
// expression (11.2.1)
module sub;
  int v;
endmodule
module m;
  sub s();
  logic [3:0] a;
  covergroup cg;
    coverpoint a { bins lo = {[0:s.v]}; }
  endgroup
endmodule
