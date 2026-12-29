module main;
  parameter string P = "AB";
  p0: assert final (string'(16'h4142) == P);
  p1: assert final (int'(P) == 'h4142);
  p2: assert final (string'(24'h410042) == P);
endmodule
