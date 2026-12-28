// As port_array13, for indexed part-selects and descending ranges.
interface pif;
  logic [3:0] a;
endinterface

module sub(pif b[0:1]);
  p0: assert final (b[0].a == 1 && b[1].a == 2);
endmodule

module dsub(pif b[1:0]);
  p1: assert final (b[1].a == 2 && b[0].a == 1);
  p2: assert final (b[1].a == 1);
endmodule

module main;
  pif q[0:3]();
  assign q[0].a = 0, q[1].a = 1, q[2].a = 2, q[3].a = 3;
  pif r[3:0]();
  assign r[0].a = 0, r[1].a = 1, r[2].a = 2, r[3].a = 3;
  sub s1(.b(q[1+:2]));
  sub s2(.b(q[2-:2]));
  dsub s3(.b(r[2:1]));
endmodule
