module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.15: the default also applies to procedural concurrent
  // assertions (16.14.6), unless they have their own disable iff.
  always @(posedge clk) begin
    // never passes, since it is disabled when x is 3 and 4
    p0: cover sequence (x == 3 ##1 x == 4);

    // passes when reaching x=6
    p1: cover sequence (x == 5 ##1 x == 6);

    // passes when reaching x=4
    p2: cover sequence (@(posedge clk) disable iff (0) x == 3 ##1 x == 4);

    if(x == 2) begin
      // never passes, since it is disabled when x is 2
      p3: cover sequence (x == 2);

      // passes when reaching x=2
      p4: cover sequence (disable iff (0) x == 2);
    end

    if(x == 6) begin
      // passes when reaching x=7
      p5: cover sequence (x == 6 ##1 x == 7);

      // never passes, since x is 6 when the statement is reached
      p6: cover sequence (x == 7);
    end
  end

  initial begin
    // never passes, since it is disabled when x is 0
    p7: cover sequence (x == 0);

    // passes when reaching x=1
    p8: cover sequence (disable iff (0) x == 0 ##1 x == 1);
  end

  // the default may be declared after the assertions
  default disable iff (x < 5);

endmodule
