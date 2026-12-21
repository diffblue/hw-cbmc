module main(input [7:0] x);
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } s_t;
  s_t s;
  assign s = x;
  p0: assert property (s.hi == x[7:4]);
  p1: assert property (s.lo != 3);
endmodule
