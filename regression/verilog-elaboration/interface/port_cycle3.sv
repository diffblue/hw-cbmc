// As port_cycle2, but the parameters of the bound instance are the
// defaults.
interface I #(parameter W=8)(); logic [W-1:0] a; endinterface
module M(I s); wire [7:0] x = 5; p0: assert final (s.W==8); p1: assert final (s.W==4); endmodule
module main;
  M u(.s(s));
  I #($bits(u.x)) s();
endmodule
