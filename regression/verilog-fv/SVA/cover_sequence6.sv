module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.15: the default applies to all concurrent assertions
  // without a disable iff, which includes cover sequence (16.14.3).
  default disable iff (x < 10);

  // passes when reaching x=10
  p0: cover sequence (1);

  // never passes, since it is disabled when x is 3 and 4
  p1: cover sequence (x == 3 ##1 x == 4);

endmodule
