// tri0 and tri1 nets that are ports, without a driver in the module
module pulled(q0, q1, i0, i1, o0, o1);
  output q0, q1;
  input i0, i1;
  output o0, o1;
  tri0 q0, i0;
  tri1 q1, i1;
  assign o0 = i0;
  assign o1 = i1;
endmodule

// a tri1 net that is an output, with a driver for bit 0 only
module part(q, d);
  output [1:0] q;
  input d;
  tri1 [1:0] q;
  assign q[0] = d;
endmodule

module copy(input [1:0] i, output [1:0] o);
  assign o = i;
endmodule

module main(input clk, input [1:0] d);

  // A net that is connected to a port of a module instance and the port
  // are one net (1800-2017 23.3.3.7), which is pulled if either is a tri0
  // or tri1 net (1800-2017 6.6.5).

  // wires without a driver, and no connection for the inputs
  wire a0, a1, a2, a3;
  pulled sa(.q0(a0), .q1(a1), .o0(a2), .o1(a3));

  // the nets outside have drivers
  wire b0, b1, b2, b3;
  assign b0 = d[0];
  assign b1 = d[1];
  pulled sb(b0, b1, d[0], d[1], b2, b3);

  // a driver by a hierarchical identifier
  wire c0, c1, c2, c3;
  assign sc.q1 = d[0];
  pulled sc(.q0(c0), .q1(c1), .o0(c2), .o1(c3));

  // tri1 nets without a driver that are connected to an input, by the
  // entire net, a part select, a concatenation and an expression
  tri1 [1:0] e;
  tri1 [3:0] f;
  tri1 g0, g1, h;
  wire [1:0] eo, fo, go, ho;
  copy se(e, eo);
  copy sf(f[2:1], fo);
  copy sg({g1, g0}, go);
  copy sh({h, 1'b0} & d, ho);

  // array of instances
  tri1 [3:0] k;
  wire [3:0] ko;
  copy sk[1:0](k, ko);

  // variables that are connected to an output
  logic m0, m1;
  logic [1:0] n;
  pulled sm(.q0(m0), .q1(m1));
  part sn(n, d[0]);

  p0: assert property (@(posedge clk) {a3, a2, a1, a0} == 4'b1010);
  p1: assert property (@(posedge clk) {b3, b2, b1, b0} == {d, d});
  p2: assert property (@(posedge clk)
    {c3, c2, c1, c0} == {2'b10, d[0], 1'b0});
  p3: assert property (@(posedge clk) e == 2'b11 && eo == 2'b11);
  p4: assert property (@(posedge clk) f == 4'b1111 && fo == 2'b11);
  p5: assert property (@(posedge clk) {g1, g0} == 2'b11 && go == 2'b11);
  p6: assert property (@(posedge clk) h == 1 && ho == {d[1], 1'b0});
  p7: assert property (@(posedge clk) k == 4'b1111 && ko == 4'b1111);
  p8: assert property (@(posedge clk) m0 == 0 && m1 == 1);
  p9: assert property (@(posedge clk) n == {1'b1, d[0]});

  // the nets that have a driver are not pulled
  p10: assert property (@(posedge clk) b0 == 0);
  p11: assert property (@(posedge clk) b3 == 1);
  p12: assert property (@(posedge clk) c1 == 1);
  p13: assert property (@(posedge clk) n[0] == 1);

endmodule
