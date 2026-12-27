module main(input clk);

  // exp throughout R does not match once exp is false before the end of the
  // match of R (1800-2017 16.9.9), even if R may still match beyond the bound.
  reg [7:0] x = 0;

  always_ff @(posedge clk)
    x <= x + 1;

  initial p0: assert property (@(posedge clk)
    x < 5 throughout x == 20 [->1]);
  initial p1: assert property (@(posedge clk)
    x < 5 throughout 1 [*20]);
  initial p2: assert property (@(posedge clk)
    x < 5 throughout (1 ##20 1));
  initial p3: assert property (@(posedge clk)
    x < 5 throughout (1 ##[1:$] x == 20));

  // these may still match beyond the bound
  initial p4: assert property (@(posedge clk)
    x < 50 throughout x == 20 [->1]);
  initial p5: assert property (@(posedge clk)
    x < 50 throughout (1 ##20 1));

endmodule
