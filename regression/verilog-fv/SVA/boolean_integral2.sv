module main(input clk, input [7:0] b);

  // The Boolean expressions of sequences and properties may have any
  // integral type (1800-2017 16.6), and are true when not zero
  // (1800-2017 12.4).
  typedef struct packed { logic [3:0] x, y; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;

  s_t s;
  u_t u;
  logic [1:0][3:0] a;

  assign s = b;
  assign u = b;
  assign a = b;

  p0: assert property (@(posedge clk) disable iff (s) b == 0);
  p1: assert property (@(posedge clk) disable iff (!s) b != 0);
  p2: assert property (@(posedge clk) (1 ##1 u) |-> b != 0);
  p3: assert property (@(posedge clk) a [*2] |-> b != 0);
  p4: assert property (@(posedge clk) s [->1] |-> b != 0);
  p5: assert property (@(posedge clk) (u throughout (1 ##1 1)) |-> b != 0);
  p6: assert property (@(posedge clk) (not a) iff b == 0);
  p7: assert property (@(posedge clk) if(s) b != 0 else b == 0);
  p8: assert property (@(posedge clk) s implies b != 0);

  always_comb
    if(b == 8'h10)
      p9: assert(u);

  c0: cover property (@(posedge clk) a && !b[0]);

  // not just the least significant bit
  r0: assert property (@(posedge clk) disable iff (!s) b[0]);
  r1: assert property (@(posedge clk) (1 ##1 u) |-> b[0]);
  r2: assert property (@(posedge clk) (not a) iff !b[0]);
  r3: assert property (@(posedge clk) u);
  r4: cover property (@(posedge clk) s && b == 0);

endmodule
