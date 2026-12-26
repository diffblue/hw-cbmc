module main(input [7:0] a, input c);

  // The operands of the conditional operator are context-determined
  // (1800-2017 11.6.1, 11.8.2): -p is evaluated with 16 bits.
  typedef struct packed { logic [3:0] x; logic [3:0] y; } s_t;
  logic [1:0][3:0] p;
  s_t s;
  logic [15:0] f1, f2;

  assign p = a;
  assign s = a;
  assign f1 = c ? -p : 8'h00;
  assign f2 = c ? -s : 8'h00;

  p1: assert final (c -> f1 == -{8'h00, a});
  p2: assert final (c -> f2 == -{8'h00, a});
  p3: assert final (f1 == 0);

endmodule
