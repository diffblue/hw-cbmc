// 19.5: system function calls in a covergroup_expression are constant
// system function calls (11.2.1)
module m;
  logic [3:0] a;
  covergroup cg;
    coverpoint a { bins r = {$urandom_range(3)}; }
  endgroup
endmodule
