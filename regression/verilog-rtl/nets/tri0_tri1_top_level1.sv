module main(clk, a, b, d, o0, o1, io);

  input clk, a, b;
  input [1:0] d;
  output o0, o1;
  inout io;

  // The inputs of the top-level module are driven by the environment,
  // and are not pulled when they are tri0 or tri1 nets (1800-2017 6.6.5).
  // The outputs without a driver are.
  tri0 a, o0;
  tri1 b, o1, io;

  // The output of a gate is a driver.
  tri0 g0, g1, g2, g3;
  tri1 [1:0] g4;
  and (g0, d[0], d[1]);
  buf (g1, g2, d[0]);
  not (g4[0], d[1]);

  // a net declaration assignment is a driver
  tri1 n = d[0];

  p0: assert property (@(posedge clk) o0 == 0 && o1 == 1);
  p1: assert property (@(posedge clk) g0 == (d[0] & d[1]));
  p2: assert property (@(posedge clk) g1 == d[0] && g2 == d[0]);
  p3: assert property (@(posedge clk) g3 == 0);
  p4: assert property (@(posedge clk) g4 == {1'b1, !d[1]});
  p5: assert property (@(posedge clk) n == d[0]);

  // not pulled
  p6: assert property (@(posedge clk) a == 0);
  p7: assert property (@(posedge clk) b == 1);
  p8: assert property (@(posedge clk) io == 1);
  p9: assert property (@(posedge clk) g0 == 0);
  p10: assert property (@(posedge clk) n == 1);

endmodule
