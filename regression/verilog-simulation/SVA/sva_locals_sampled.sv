// Sampled value functions in expressions with local variables and in
// their initial values (16.9.3, 16.10), and the subroutine calls of match
// items in the first operand of `within` (16.11).
module top;
  logic clk = 0;
  logic [7:0] d = 0;
  always #5 clk = ~clk;
  always @(posedge clk) d <= d + 1;  // sampled: 0, 1, 2, 3, ...

  // the actual is evaluated when the instance starts: d - 1
  sequence s(local input logic [7:0] a, int k);
    ##1 (d == a + k);
  endsequence
  a1: assert property (@(posedge clk) disable iff (d < 1) s($past(d), 2))
    else $display("FAIL a1 %0t", $time);
  a2: assert property (@(posedge clk) disable iff (d < 1) s($past(d), 1))
    else $display("a2 fails at %0t (expected)", $time);

  property q3;
    int y = $past(d);
    d > 0 |=> y == $past(d, 2) && $changed(d);
  endproperty
  a3: assert property (@(posedge clk) q3) else $display("FAIL a3 %0t", $time);

  property q4;
    int y;
    (1, y = d) |-> y inside {[0:3]};
  endproperty
  a4: assert property (@(posedge clk) q4) else $display("FAIL a4 %0t", $time);

  // one call for each match of the first operand in each attempt, at the
  // tick where the match ends
  c: cover property (@(posedge clk)
    (1, $display("hit %0t", $time)) within (1 ##1 1 ##1 1));

  initial #38 $finish;
endmodule
