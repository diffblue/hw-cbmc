module main(input clk);

  logic [1:0] q = 0;

  always_ff @(posedge clk)
    if (q < 3) q <= q + 1;

  // q is 0, 1, 2, 3, 3, ...; the gate !q[0] holds when q is 0 and 2.
  // 1800-2017 16.9.3: only ticks at which the gate holds count.
  p0: assert property (@(posedge clk) q == 2 |-> $past(q, 1, !q[0]) == 1);
  p1: assert property (@(posedge clk) q == 2 |-> $past(q, 1, !q[0]) == 0);
  p2: assert property (@(posedge clk) q == 3 |-> $past(q, 1, !q[0]) == 2);
  p3: assert property (@(posedge clk) q == 3 |-> $past(q, 2, !q[0]) == 0);
  p4: assert property (@(posedge clk) q == 2 |-> $past(q, 2, !q[0]) == 0);
  p5: assert property (@(posedge clk) q == 3 && $past(q) == 2 |-> $past(q, 1, q[0]) == 1);

endmodule
