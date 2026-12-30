// Two interface ports with different parameters are declared together
// in the body of a module with a non-ANSI header.
interface I #(parameter W=8)(); logic a; modport mp(input a); endinterface
module M(s, t); I.mp s, t;
  p0: assert final (s.W==8);
  p1: assert final (s.W==4);
  p2: assert final (t.W==4);
endmodule
module main; I s(); I #(4) t(); M u(.s(s), .t(t)); endmodule
