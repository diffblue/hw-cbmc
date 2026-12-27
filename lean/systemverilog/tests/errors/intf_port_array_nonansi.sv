// An array of interface ports declared in the body of a module with a
// non-ANSI header (25.5): not supported, like the arrays of interface
// instances.
interface bus; logic a; modport sink(input a); endinterface
module sub(i, o);
  bus.sink i [1:0];
  output o;
  assign o = i[1].a;
endmodule
