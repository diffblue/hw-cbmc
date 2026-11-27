// As port_cycle2, with an interface between u and i, whose interface port
// is bound to i.
interface I #(parameter W=8)(); logic [W-1:0] d; endinterface
interface J(I p); endinterface
module M(J b); wire [3:0] z; p0: assert final (b.p.W==8); p1: assert final (b.p.W==4); endmodule
module main; M u(.b(j)); J j(.p(i)); I #($bits(u.z)) i(); endmodule
