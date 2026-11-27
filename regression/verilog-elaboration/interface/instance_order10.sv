// The parameter values of the interface instances that are bound to ports
// connected by a wildcard refer to f, which is declared later, with $root
// and in a type.
interface I #(parameter W=8)(); logic [W-1:0] a; endinterface
module M1(I s); p0: assert final (s.W==7); p1: assert final (s.W==8); endmodule
module M2(I r); p2: assert final (r.W==7); endmodule
module F; wire [6:0] q = 5; endmodule
module main;
  M1 u1(.*);
  M2 u2(.*);
  F f();
  I #($bits($root.main.f.q)) s();
  I #($bits(logic [$bits(f.q)-1:0])) r();
endmodule
