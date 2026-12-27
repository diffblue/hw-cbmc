// An assignment pattern as an operand of ?: (10.8: in an assignment-like
// context, the second and third operands of a conditional operator are in
// that context; 10.9: without a context, the other operand gives the type).
module pattern_conditional (input logic c, d, input logic [1:0] a, output logic [2:0] o);
  typedef struct packed { logic [1:0] x; logic y; } s_t;
  typedef struct { int i; logic [3:0] j; } u_t;
  s_t s, s2, s3;
  u_t u;
  int arr [3];
  assign s = c ? '0 : '{x: a, y: 1'b1};
  assign s2 = c ? '{x: a, y: 1'b0} : '{default: '1};
  assign s3 = c ? s : '{a, d};
  assign o = s ^ s2 ^ s3;
  always_comb begin
    u = d ? '{i: 1, j: 4'h2} : '{default: 0};
    arr = c ? '{1, 2, 3} : (d ? '{default: 7} : '{4, 5, 6});
  end
  function automatic s_t f(logic k);
    return k ? '{x: 2'b10, y: 1'b0} : '{x: 2'b01, y: 1'b1};
  endfunction
  initial $display("%p", c ? s : '{x: 1, y: 0});
endmodule
