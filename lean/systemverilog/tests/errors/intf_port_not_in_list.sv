// An interface port declaration for a name that is not in the port list
// of the non-ANSI header (23.2.2.1, 25.5).
interface bus; logic a; modport sink(input a); endinterface
module sub(x);
  input x;
  bus.sink i;
endmodule
