// 19.5: a net in a covergroup_expression
module m;
  logic [3:0] a;
  wire [3:0] w = a;
  covergroup cg;
    coverpoint a { bins t = (0 => 1 [* w]); }
  endgroup
endmodule
