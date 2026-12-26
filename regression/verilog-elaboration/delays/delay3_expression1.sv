module main(input a, b);

  parameter d = 1;

  // 1800-2017 A.2.2.3: delay3 and delay2 take mintypmax expressions
  wire #(-d) w1 = a;
  wire #(d + 1, d) w2 = b;
  wire w3, w4, w5;
  assign #(d + 1) w3 = a;
  assign #(1:2:3, 4, d * 2) w4 = b;
  and #(d + 1, 2) g1(w5, a, b);

  // the delays are ignored
  p1: assert final (w1 == a);
  p2: assert final (w2 == b);
  p3: assert final (w3 == a);
  p4: assert final (w4 == b);
  p5: assert final (w5 == (a && b));

endmodule
