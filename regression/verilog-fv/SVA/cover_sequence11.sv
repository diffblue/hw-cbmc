module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  default disable iff (x == 4);

  // 1800-2017 16.12: the attempt is disabled if the condition becomes true
  // at any time during the attempt, and not only when the attempt begins.

  // never passes, since the only match is from 2 to 5
  p0: cover sequence (x == 2 ##3 1);

  // never passes, since the match ends when x is 4
  p1: cover sequence (x == 2 ##2 1);

  // passes when reaching x=3, before the condition becomes true
  p2: cover sequence (x == 2 ##1 1);

  // passes when reaching x=8, after the condition was true
  p3: cover sequence (x == 5 ##3 1);

  // passes with the match from 2 to 3
  p4: cover sequence (x == 2 ##[1:3] 1);

  // the same with disable iff in the statement
  p5: cover sequence (disable iff (x == 7) x == 5 ##3 1);
  p6: cover sequence (disable iff (x == 7) x == 2 ##3 1);

  // the same with a path condition
  always @(posedge clk)
    if(x == 2) begin
      p7: cover sequence (##3 1);
      p8: cover sequence (##1 1);
    end

endmodule
