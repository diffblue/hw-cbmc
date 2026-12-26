module main;
  enum logic [1:0] {A = 0, B = 2'bxx, C = 1} e;
  p1: assert final (C == 1);
endmodule
