module main;

  // integer atom types as enum base types
  enum byte {A, B} e1;
  enum integer {C, D} e2;
  enum shortint unsigned {E, F} e3;

  p1: assert final ($bits(e1) == 8);
  p2: assert final ($bits(e2) == 32);
  p3: assert final ($bits(e3) == 16);

endmodule
