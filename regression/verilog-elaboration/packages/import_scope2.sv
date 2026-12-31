package my_pkg;
  parameter P = 3;
  parameter Q = 4;
endpackage

module main;
  import my_pkg::*;

  // hides my_pkg::P
  parameter P = 9;

  p0: assert final (P == 9);
  p1: assert final (Q == 4);
endmodule
