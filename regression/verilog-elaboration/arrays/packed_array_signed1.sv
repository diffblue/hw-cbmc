module main;

  // 1800-2017 7.4.1: "If a packed array is declared as signed, then the
  // array viewed as a single vector shall be signed. The individual
  // elements of the array are unsigned unless they are of a named type
  // declared as signed."
  logic signed [1:0][3:0] s;
  assign s = 8'h8f;

  p1: assert final (s < 0);
  p2: assert final ((s >>> 4) == 8'shf8);
  p3: assert final (s[1] > 0);
  p4: assert final (s[1] < 0);

endmodule
