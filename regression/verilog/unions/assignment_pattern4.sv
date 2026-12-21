module main(input clk);

  // The first member of a packed union is a packed struct
  // (1800-2023 7.2.1, 7.3.1).
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
  typedef union packed { pair_t p; logic [7:0] v; } u_t;

  u_t r = '{ v: 8'h10 };

  always_ff @(posedge clk)
    r <= '{ v: r.v + 8'h10 };

  // r.v is a multiple of 16
  p0: assert property (r.p.lo == 0);
  p1: assert property (r.p.hi == r.v[7:4] && r.v[3:0] == 0);

endmodule
