// 19.5: only non-ref arguments of the covergroup in a
// covergroup_expression
module m;
  logic [3:0] a;
  covergroup cg (ref int lim);
    coverpoint a { bins lo[lim] = {[0:7]}; }
  endgroup
endmodule
