// P = Q and Q = P + 1 have no solution (23.10.4.1)
module top;
  parameter int P = 0;
  sub s ();
  defparam s.Q = P + 1;
endmodule
module sub;
  parameter int Q = 0;
  defparam top.P = Q;
endmodule
