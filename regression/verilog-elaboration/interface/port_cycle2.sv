// The parameter value of i refers to u, whose interface port is bound to
// i, and which hence must be parameterized before i. The port cannot get
// the parameters of i.
interface I #(parameter W=8)(); logic a; endinterface
module M(I b); wire [3:0] z; p0: assert final (b.W==4); p1: assert final (b.W==8); endmodule
module main; M u(.b(i)); I #($bits(u.z)) i(); endmodule
