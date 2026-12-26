module main(input clk, input a);

  // A gate output connected to an element that does not exist drives no
  // bit (1800-2017 7.4.6), also when the flattened position lies within
  // the net.
  tri1 t0 [0:1][0:1];
  tri1 [1:0][1:0] t1;
  tri0 [3:0] t2;
  buf g0(t0[0][2], a);
  buf g1(t1[0][2], a);
  buf g2(t2[1], a);

  p0: assert property (@(posedge clk)
    t0[0][0] && t0[0][1] && t0[1][0] && t0[1][1]);
  p1: assert property (@(posedge clk) t1 == 4'b1111);
  p2: assert property (@(posedge clk) t2 == {2'b00, a, 1'b0});
  p3: assert property (@(posedge clk) a == 1'b1);

endmodule
