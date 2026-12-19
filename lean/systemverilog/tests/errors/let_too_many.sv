// too many arguments to a let (11.12)
module m;
  logic a, d;
  let tmp = a;
  initial d = tmp(a);
endmodule
