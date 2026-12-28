// only an interface (or a checker) is bound into an interface: here a
// program into the listed instances of an interface (A.1.4, footnote 4
// of A.10)
interface bus (input logic a); endinterface
program chk (input logic a); endprogram
module top;
  logic a;
  bus b (a);
  bind bus: b chk c (a);
endmodule
