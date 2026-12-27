// the names of a let body must be declared where the let is (11.12)
module m;
  logic a, d;
  let f(x) = x & nosuch;
  initial d = f(a);
endmodule
