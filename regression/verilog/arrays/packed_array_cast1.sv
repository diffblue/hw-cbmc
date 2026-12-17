module main;

  // A packed array is integral (1800-2017 6.11.1), and can hence be the
  // operand of $signed and $unsigned (1800-2017 11.7) and of a size cast
  // (1800-2017 6.24.1), as the vector of its bits (1800-2017 7.4.1).
  logic [1:0][3:0] a;
  assign a = 8'h8f;

  p1: assert final ($signed(a) < 0);
  p2: assert final ($unsigned(a) == 8'h8f);
  p3: assert final (4'(a) == 4'hf);
  p4: assert final (16'(a) == 16'h008f);
  p5: assert final ($signed(a) > 0);

endmodule
