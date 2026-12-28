// Concurrent assertions in procedural code (16.14.6): there is an attempt
// when the procedure reaches the statement, at the next tick of the clock
// of the assertion.  The conditions of the procedure use current values,
// the assertion uses sampled values.
module tb;
  logic clk = 0, sclk = 0;
  int x = 0;
  always #5 clk = ~clk;
  always #3 sclk = ~sclk;
  always @(posedge clk) x <= x + 1;
  // x is 0, 1, 2, ... at the ticks 5, 15, 25, ... of clk, both when
  // sampled and when read by the procedures below

  // a branch that is taken once, and one that is never taken at x == 2
  always @(posedge clk) begin : blk
    int t;
    t = x;
    if (t == 2)
      a0: assert property (x != 2);                 // fails at 25
    else
      a1: assert property (x != 2);                 // no attempt at 25
  end

  // a loop: the statement is executed twice per tick
  always @(posedge clk)
    for (int i = 0; i < 2; i++)
      if (x == 3)
        a2: assert property (x != 3);               // fails at 35

  // a generate block
  if (1) begin : g
    always @(posedge clk)
      if (x == 4)
        a3: assert property (x != 4);               // fails at 45
  end

  always @(posedge clk)
    case (x)
      5: a4: assert property (x != 5);              // fails at 55
      default: a5: assert property (x != 5);        // no attempt at 55
    endcase

  // an initial procedure: one attempt, at the first tick
  initial
    a6: assert property (@(posedge clk) x == 0 ##1 x == 7);   // fails at 15
  initial
    a7: assert property (@(posedge clk) x == 1 |=> x == 7);   // holds

  // a clock of its own: executed at 15, when sclk has a tick as well
  // (3, 9, 15, ...)
  always @(posedge clk)
    if (x == 1)
      a8: assert property (@(posedge sclk) 0);      // fails at 15

  // an attempt with two cycles
  always @(posedge clk)
    if (x == 2)
      a9: assert property (x == 2 ##1 x == 9);      // fails at 35

  // cover statements
  always @(posedge clk)
    if (x == 6) begin
      c0: cover property (x == 6) $display("c0 at %0t", $time);   // at 65
      c1: cover property (x == 3) $display("c1 at %0t", $time);   // never
      c2: cover sequence (x == 6 ##1 x == 7) $display("c2 at %0t", $time); // at 75
    end
    else
      c3: cover property (x == 6) $display("c3 at %0t", $time);   // never

  initial #80 $finish;
endmodule
