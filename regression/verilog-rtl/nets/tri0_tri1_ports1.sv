// a variable output port
module sub_reg(output reg q, input clk, input d);
  always @(posedge clk) q <= d;
endmodule

// drives bit 0 of its output only
module leaf(output [2:0] q, input d);
  assign q[0] = d;
endmodule

// passes its output on to a submodule
module mid(output [2:0] q, input d);
  leaf l(q, d);
endmodule

// drives the bit of its output that is given by a parameter
module one #(parameter B = 0) (output [2:0] q, input d);
  assign q[B] = d;
endmodule

module main(input clk, input [3:0] d);

  // The drivers of tri0 and tri1 nets may be in a module instance. The
  // bits that have no driver there read their pull value 0 / 1
  // (1800-2017 6.6.5, 23.3.3.7).

  // a variable drives the net
  tri1 a;
  sub_reg sa(a, clk, d[0]);

  // two levels of hierarchy
  tri1 [2:0] b;
  mid sb(b, d[0]);

  // connection by a part select
  tri1 [4:0] c;
  leaf sc(c[3:1], d[0]);

  // connection by a concatenation
  tri0 e0, e2;
  tri1 e1;
  leaf se({e2, e1, e0}, d[0]);

  // several drivers, for different bits
  tri1 [2:0] f;
  one #(0) sf0(f, d[0]);
  one #(2) sf2(f, d[2]);

  // a continuous assignment, a gate and an instance
  tri0 [5:0] g;
  assign g[5] = d[3];
  and (g[4], d[0], d[1]);
  leaf sg(g[2:0], d[2]);

  // array of instances
  tri1 [5:0] h;
  leaf sh[1:0](h, d[1:0]);

  p0: assert property (@(posedge clk) ##1 a == $past(d[0]));
  p1: assert property (@(posedge clk) b == {2'b11, d[0]});
  p2: assert property (@(posedge clk) c == {3'b111, d[0], 1'b1});
  p3: assert property (@(posedge clk) {e2, e1, e0} == {2'b01, d[0]});
  p4: assert property (@(posedge clk) f == {d[2], 1'b1, d[0]});
  p5: assert property (@(posedge clk)
    g == {d[3], d[0] & d[1], 3'b000, d[2]});
  p6: assert property (@(posedge clk) h == {2'b11, d[1], 2'b11, d[0]});

  // the bits that are driven are not pulled
  p7: assert property (@(posedge clk) a == 1);
  p8: assert property (@(posedge clk) b[0] == 1);
  p9: assert property (@(posedge clk) e0 == 0);
  p10: assert property (@(posedge clk) g[4] == 0);

endmodule
