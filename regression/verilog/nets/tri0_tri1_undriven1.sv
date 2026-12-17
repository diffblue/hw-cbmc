module main(input clk, input [3:0] a);

  // tri0 and tri1 nets, and bits of them, that have no driver read their
  // pull value 0 / 1 (1800-2017 6.6.5).
  tri0 t0;
  tri1 t1;
  tri0 [3:0] v0;
  tri1 [3:0] v1;
  assign v0[1] = a[1];
  assign v1[2] = a[2];

  p0: assert property (@(posedge clk) t0 == 1'b0);
  p1: assert property (@(posedge clk) t1 == 1'b1);
  p2: assert property (@(posedge clk) v0 == {2'b00, a[1], 1'b0});
  p3: assert property (@(posedge clk) v1 == {1'b1, a[2], 2'b11});
  p4: assert property (@(posedge clk) t0 == 1'b1);
  p5: assert property (@(posedge clk) v1[0] == 1'b0);

endmodule
