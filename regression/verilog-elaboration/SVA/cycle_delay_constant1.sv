module main(input clk);

  typedef enum { ZERO, ONE, TWO, THREE } enum_t;

  parameter enum_t P = THREE;

  // 6.20.7: a parameter may have the value $
  parameter Q = $;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.7: the delays are constant expressions, which
  // may have an enum type.
  p0: assert property (x == 0 |-> ##TWO x == 2);
  p1: assert property (x == 0 |-> ##[ONE:P] x == 3);

  // the upper bound of a range may be a parameter with value $
  p2: assert property (x == 0 |-> ##[1:Q] x == 3);
  p3: assert property (x == 0 |-> 1[*1:Q] ##0 x == 3);
  p4: assert property (x == 0 |-> always[1:Q] x >= 1);
  p5: assert property (x == 0 |-> s_eventually[1:Q] x == 3);

  // these fail
  p6: assert property (x == 0 |-> ##TWO x == 3);
  p7: assert property (x == 0 |-> always[1:Q] x <= 5);

endmodule
