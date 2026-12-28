// only an interface (or a checker) is bound into an interface: here the
// target scope is an interface and the instantiation a module (A.1.4,
// footnote 4 of A.10)
interface bus (input logic a); endinterface
module chk (input logic a); endmodule
module top; logic a; bus b (a); endmodule
bind bus chk c (a);
