// As parameter21, with the ports connected by a wildcard.
interface I #(parameter W=8)(); logic a; modport mp(input a); endinterface
module M(s, t); I.mp s, t;
  p0: assert final (s.W==8);
  p1: assert final (s.W==4);
  p2: assert final (t.W==4);
endmodule
module main; I s(); I #(4) t(); M u(.*); endmodule
