module main(input clk, input [1:0] a);

  // A vector connected to a scalar terminal of a gate: the gate drives
  // the least significant bit only; the other bits have no driver.
  tri1 [1:0] t0;
  tri0 [3:0] t1;
  tri1 [2:0] t2;

  not g0(t0, 1'b1);
  and g1(t1, a[0], a[1]);
  buf g2(t2, a[1]);

  p0: assert property (@(posedge clk) t0 == 2'b10);
  p1: assert property (@(posedge clk) t1 == {3'b000, a[0] & a[1]});
  p2: assert property (@(posedge clk) t2 == {2'b11, a[1]});
  p3: assert property (@(posedge clk) a == 2'b11);
  p4: assert property (@(posedge clk) 0);

endmodule
