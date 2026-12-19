// an unknown formal in a named argument (11.12)
module m;
  logic a, b, d;
  let eq(x, y = b) = x == y;
  initial d = eq(.x(a), .z(b));
endmodule
