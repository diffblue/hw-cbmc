module sub1(input clk, input int x);

  // The default in main does not apply to instances (1800-2017 16.15).
  // Passes when reaching x=3.
  p0: cover sequence (x == 3);

endmodule

module sub2(input clk, input int x);

  default disable iff (x == 4);

  // passes when reaching x=3
  p0: cover sequence (x == 3);

  // never passes, owing to the default
  p1: cover sequence (x == 4);

endmodule

module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  default disable iff (x < 5);

  sub1 s1(clk, x);
  sub2 s2(clk, x);

  // 1800-2017 16.15: a generate block may have its own default
  if(1) begin : g
    default disable iff (x == 6);

    // passes when reaching x=3
    p0: cover sequence (x == 3);

    // never passes, owing to the default of the generate block
    p1: cover sequence (x == 6);

    // passes when reaching x=6
    p2: cover sequence (disable iff (x == 3) x == 6);
  end

endmodule
