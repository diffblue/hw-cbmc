// An array of interface ports is connected to an expression that is not
// an array of interface instances, a part-select of one, or an assignment
// pattern.
interface I; logic [3:0] a; endinterface
module n(I b[0:1]); p0: assert final (b[0].a == 1); endmodule
module main(input c);
  I q[0:1](); I r[0:1]();
  n v(.b(c ? q : r));
endmodule
