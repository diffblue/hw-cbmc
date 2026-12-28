module main;

  // The base and the digits of a hexadecimal literal are case insensitive
  // (1800-2017 5.7.1).
  p0: assert final (8'Hfe == 254);
  p1: assert final (8'He0 == 224);
  p2: assert final (8'SHfe == -2);
  p3: assert final ('H1e == 30);

  parameter P = 16'Hbeef;
  p4: assert final (P == 48879);

  // other combinations of upper and lower case
  p5: assert final (8'hfe == 254);
  p6: assert final (8'hFE == 254);
  p7: assert final (8'HFE == 254);
  p8: assert final (8'Hfd == 253);

  p9: assert final (8'Hfe == 0);
  p10: assert final ($bits(12'Hbee) == 12);

endmodule
