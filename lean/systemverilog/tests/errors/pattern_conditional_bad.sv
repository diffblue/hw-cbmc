module m (input logic c);
  typedef struct packed { logic [1:0] x; logic y; } s_t;
  s_t s;
  assign s = c ? '{x: 1, z: 0} : '0;
endmodule
