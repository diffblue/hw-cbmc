module main(input clk, input [7:0] b);

  // A packed union as a condition is true if and only if it is
  // nonzero, i.e., all of its bits count (1800-2017 7.3.1, 11.4.7, 12.4).
  typedef struct packed { logic [3:0] x, y; } s_t;
  union packed { logic [7:0] w; s_t s; } v;
  assign v = b;

  logic r_if;
  always_comb
    if(v)
      r_if = 1;
    else
      r_if = 0;

  wire r_conditional = v ? 1 : 0;

  p0: assert property (@(posedge clk) !v == (b == 0));
  p1: assert property (@(posedge clk) (v && 1) == (b != 0));
  p2: assert property (@(posedge clk) (v || 0) == (b != 0));
  p3: assert property (@(posedge clk) r_conditional == (b != 0));
  p4: assert property (@(posedge clk) r_if == (b != 0));
  p5: assert property (@(posedge clk) !v == !b[0]);

endmodule
