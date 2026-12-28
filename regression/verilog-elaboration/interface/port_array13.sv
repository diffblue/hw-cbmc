// An array of interface ports is connected to a part-select of an array of
// interface instances (1800-2017 7.4.6, 25.4). The elements of the ports
// are bound to the selected elements pairwise, left index to left index.
interface pif;
  logic [3:0] a;
endinterface

module sub(pif b[0:1]);
  p0: assert final (b[0].a == 1 && b[1].a == 2);
  p1: assert final (b[0].a == 2);
endmodule

module main;
  pif q[0:3]();
  assign q[0].a = 0, q[1].a = 1, q[2].a = 2, q[3].a = 3;
  sub s(.b(q[1:2]));
endmodule
