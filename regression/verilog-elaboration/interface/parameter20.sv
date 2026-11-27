// The parameter values refer to a member of f with $root, and in types.
interface I #(parameter W = 8)(); logic [W-1:0] d; endinterface
module use_i(I p); endmodule
module foo(input x); wire [6:0] q = 5; endmodule
module main(input x);
  use_i u1(.p(i1)), u2(.p(i2)), u3(.p(i3));
  foo f(x);
  I #($bits($root.main.f.q)) i1();
  I #($bits(logic [$bits(f.q)-1:0])) i2();
  I #($bits(type(f.q))) i3();
  p0: assert final ($bits(u1.p.d) == 7);
  p1: assert final ($bits(u2.p.d) == 7);
  p2: assert final ($bits(u3.p.d) == 7);
  p3: assert final ($bits(u3.p.d) == 8);
endmodule
