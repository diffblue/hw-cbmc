module main(input [7:0] a);

  // The case expression and the case items may have any integral type,
  // and are compared as vectors (1800-2017 12.5), e.g., a packed struct
  // or a packed union.
  typedef struct packed { logic [3:0] x; logic [3:0] y; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;

  s_t s;
  u_t u;
  logic [1:0] k, l;

  assign s = a;
  assign u = a;

  always_comb
    case(s)
      8'h12: k = 1;
      default: k = 2;
    endcase

  always_comb
    case(8'h12)
      u: l = 1;
      default: l = 2;
    endcase

  p1: assert final (a == 8'h12 -> k == 1 && l == 1);
  p2: assert final (a != 8'h12 -> k == 2 && l == 2);
  p3: assert final (k == 1);

endmodule
