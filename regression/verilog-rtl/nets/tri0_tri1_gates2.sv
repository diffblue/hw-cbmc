module main(input clk, input d, input c);

  // The data and control inputs of conditional buffers and inverters,
  // MOS switches and pass switches do not drive a net (1800-2017 28.5,
  // 28.7, 28.8).
  tri1 en; tri0 data; wire q0, q1, q2;
  bufif1 g0(q0, data, en);
  notif0 g1(q1, d, en);
  nmos   g2(q2, d, en);

  tri1 a; tri0 b; tri1 ctrl;
  tranif1 g3(a, b, ctrl);

  p0: assert property (@(posedge clk) en == 1'b1);
  p1: assert property (@(posedge clk) data == 1'b0);
  p2: assert property (@(posedge clk) ctrl == 1'b1);
  p3: assert property (@(posedge clk) d == 1'b1);

endmodule
