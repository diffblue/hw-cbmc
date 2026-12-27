// a formal without a default needs an actual argument (11.12)
module m;
  logic a, b, d;
  let eq(x, y) = x == y;
  initial d = eq(a);
endmodule
