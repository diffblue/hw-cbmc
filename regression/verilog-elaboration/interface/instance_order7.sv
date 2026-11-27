// The connection of the interface port of j is an element of an array of
// interface instances, whose index refers to cfg, which is declared later.
interface cfg_if; localparam SEL = 1; endinterface
interface I; logic a; endinterface
interface J(I p); wire x = p.a; endinterface
module leaf(J s); p0: assert final (s.x); p1: assert final (!s.x); endmodule
module main;
  I arr[0:1]();
  assign arr[0].a = 0, arr[1].a = 1;
  leaf l(.s(j));
  cfg_if cfg();
  J j(.p(arr[cfg.SEL]));
endmodule
