module main;

  logic c = 1;

  // 1800-2017 11.4.11, 11.3.1: if an operand of the conditional operator is
  // real, the result is real, and otherwise, it is shortreal if an operand
  // is shortreal.  realtime is a synonym of real (6.12.1).
  shortreal sr = 0.1;
  real r = 0.1;
  realtime rt = 1.5;
  int i = -3;
  bit [3:0] v = 9;
  enum { A = 5, B } e;
  struct packed { bit [3:0] x; } s;

  // unpacked arrays of equivalent types (6.22.2)
  byte unsigned a1 [1:0] = '{1, 2};
  bit [7:0] a2 [0:1] = '{3, 4}, q [0:1];

  initial begin
    $display("0: %s", $typename(c ? sr : r));
    $display("1: %s", $typename(c ? r : sr));
    $display("2: %s", $typename(c ? rt : r));
    $display("3: %s", $typename(c ? r : rt));
    $display("4: %s", $typename(c ? rt : sr));
    $display("5: %s", $typename(c ? sr : i));
    $display("6: %s", $typename(c ? i : r));
    $display("7: %s", $typename(c ? e : r));
    $display("8: %s", $typename(c ? r : s));
    $display("9: %s", $typename(c ? i : v));
    q = c ? a1 : a2;
    $display("array: %0d %0d", q[0], q[1]);
    c = 0;
    q = c ? a1 : a2;
    $display("array: %0d %0d", q[0], q[1]);
  end

endmodule
