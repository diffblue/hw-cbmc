package pkg;
  typedef struct packed { logic [3:0] x; } s_t;
  s_t top;
endpackage

module sub;
  import pkg::*;

  // 'top' is the wildcard-imported package variable pkg::top, and
  // must not be mistaken for an upward reference to the top-level
  // module that happens to have the same name.
  wire [3:0] w = top.x;

  always assert property (w == top.x);
endmodule

module top;
  sub s();
endmodule
