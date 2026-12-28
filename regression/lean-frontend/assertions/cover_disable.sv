// The disable condition of a cover statement and the cycles of a match
module main(input clk);
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;

  // 1800-2017 16.12: the attempt is disabled if the condition holds at any
  // time during the attempt, and not only when the attempt begins.

  // the only match is from x == 2 to x == 5
  c0: cover sequence (@(posedge clk) disable iff (x == 4) x == 2 ##3 1);
  // the match ends at x == 3, before the condition holds
  c1: cover sequence (@(posedge clk) disable iff (x == 4) x == 2 ##1 1);
  // the match begins after the condition has held
  c2: cover sequence (@(posedge clk) disable iff (x == 4) x == 5 ##3 1);

  // the same for a sequence in cover property
  c3: cover property (@(posedge clk) disable iff (x == 4) x == 2 ##3 1);
  c4: cover property (@(posedge clk) disable iff (x == 4) x == 2 ##1 1);

  // a single cycle
  c5: cover property (@(posedge clk) disable iff (x == 4) x == 4);

  // with a path condition
  always @(posedge clk)
    if (x == 2) begin
      c6: cover sequence (disable iff (x == 4) ##3 1);
      c7: cover sequence (disable iff (x == 4) ##1 1);
      c8: cover property (disable iff (x == 4) 1 ##3 1);
    end
endmodule
