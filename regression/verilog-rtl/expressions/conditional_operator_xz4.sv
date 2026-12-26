module main(input c1, input c2);

  // 1800-2017 11.4.11: nested conditional operators on unpacked arrays
  // with conditions that are ambiguous (x) in some states only. The
  // elements are combined one by one: an element that matches is kept,
  // and otherwise, it is the value given by Table 7-1.
  typedef bit [7:0] t [3:0];
  t a0 = '{1, 2, 3, 4}, a1 = '{1, 9, 3, 9}, a2 = '{1, 2, 7, 7}, y;

  // The conditions are x when c1 or c2 are set, and true otherwise.
  assign y = (c2 ? 1'bx : 1'b1) ? ((c1 ? 1'bx : 1'b1) ? a0 : a1) : a2;

  // both conditions are true: a0
  p0: assert final (c1 || c2 ||
                    (y[3] == 1 && y[2] == 2 && y[1] == 3 && y[0] == 4));

  // the inner condition is ambiguous: a0 combined with a1
  p1: assert final (!c1 || c2 ||
                    (y[3] == 1 && y[2] == 0 && y[1] == 3 && y[0] == 0));

  // the outer condition is ambiguous: a0 combined with a2
  p2: assert final (c1 || !c2 ||
                    (y[3] == 1 && y[2] == 2 && y[1] == 0 && y[0] == 0));

  // both are ambiguous: a0 combined with a1, and then with a2
  p3: assert final (!c1 || !c2 ||
                    (y[3] == 1 && y[2] == 0 && y[1] == 0 && y[0] == 0));

  // fails when a condition is ambiguous
  n0: assert final (y[2] == 2 && y[1] == 3);

endmodule
