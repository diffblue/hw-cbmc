module main(input clk);

  typedef enum { ZERO, ONE, TWO, THREE } enum_t;

  parameter enum_t P = THREE;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2, 16.12: the bounds are constant expressions, which
  // may have an enum type.
  p0: assert property (x == 0 |-> 1[*THREE] ##0 x == 2);
  p1: assert property (x == 0 |-> 1[*ONE:P] ##0 x == 2);
  p2: assert property (x == 0 |-> (x != 0)[->TWO] ##0 x == 2);
  p3: assert property (x == 0 |-> (x == 1)[=ONE] ##1 x == 3);
  p4: assert property (x == 0 |-> nexttime[P] x == 3);
  p5: assert property (x == 0 |-> s_nexttime[TWO] x == 2);
  p6: assert property (x == 0 |-> always[ZERO:P] x <= 3);
  p7: assert property (x == 0 |-> s_eventually[ONE:P] x == 3);

  // these fail
  p8: assert property (x == 0 |-> 1[*THREE] ##0 x == 3);
  p9: assert property (x == 0 |-> nexttime[P] x == 2);
  p10: assert property (x == 0 |-> always[ZERO:P] x <= 2);

endmodule
