// As port_cycle3, with the port connected by a wildcard.
interface I #(parameter W=8)(); logic [W-1:0] a; endinterface
module M(I s); wire [7:0] x = 5; p0: assert final (s.W==8); p1: assert final (s.W==4); endmodule
module main;
  M u(.*);
  I #($bits(u.x)) s();
endmodule
