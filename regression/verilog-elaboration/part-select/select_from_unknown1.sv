module main;

  // Selects of the known bits of a constant with x (1800-2017 11.5.1)
  localparam [0:7] P = 8'b01x1xxz0;

  p0: assert final (P[0:1] == 2'b01);
  p1: assert final (P[3 +: 1] == 1);
  p2: assert final (P[1 -: 2] == 2'b01);
  p3: assert final (P[7] == 0);
  p4: assert final (P[3]);
  p5: assert final (P[0:1] == 2'b10);

endmodule
