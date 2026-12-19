// Parse trees checked by tests/run.sh (--show-parse)
module trees;
  logic a, b, c, q, z, y;
  int d;
  // L01: a timing control without parentheses takes a name only (A.6.5)
  initial z = @q (a) & b;
  initial z = #d (a) + b;
  // L02: a generate `if` without begin/end has exactly one item (A.4.2)
  if (1) localparam p = 1;
  byte e;
  // unary operators take a primary (A.8.3); attributes are dropped
  assign y = -(-a) + (* x *) ~&(b);
endmodule
