module main(input clk, input [7:0] a);

  // The Boolean expressions of a sequence or property may have any
  // integral type (1800-2017 16.6), e.g., a packed array, a packed struct
  // or an enum; they are true when not zero (1800-2017 12.4).
  typedef struct packed { logic [3:0] x; logic [3:0] y; } s_t;
  typedef enum logic [1:0] { A, B } e_t;

  logic [1:0][3:0] w;
  s_t s;
  e_t e;

  assign w = a;
  assign s = a;
  assign e = a[0] ? A : B;

  p1: assert property (@(posedge clk) w |-> a != 0);
  p2: assert property (@(posedge clk) s |-> a != 0);
  p3: assert property (@(posedge clk) e |-> !a[0]);
  p4: assert property (@(posedge clk) w);

endmodule
