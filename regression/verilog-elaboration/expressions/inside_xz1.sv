module main(input [3:0] a);

  localparam logic [3:0] P = 4'b10x0;

  // 1800-2017 11.4.13: the comparisons with the bounds of a range are
  // relational operators, which yield x if an operand has x or z.
  // The range then does not match.
  p1: assert final (!(P inside {[4'd0:4'd15]}));
  p2: assert final (!(a inside {[4'bx000:4'd15]}));
  p3: assert final (!(a inside {[4'd0:4'b1z11]}));
  p4: assert final (a inside {[4'bx000:4'd15], a});
  p5: assert final ((a inside {[4'd3:4'd5]}) == (a >= 3 && a <= 5));

  // these must be refuted
  n1: assert final (P inside {[4'd0:4'd15]});
  n2: assert final (a inside {[4'bx000:4'd15]});

endmodule
