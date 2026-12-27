module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.14.6: there is only an attempt when the procedural code
  // reaches the statement.
  always @(posedge clk) begin
    if(x == 5) begin
      // passes when reaching x=6
      p0: cover sequence (x == 5 ##1 x == 6);

      // never passes, since x is 5 when the statement is reached
      p1: cover sequence (x == 3);

      // passes when reaching x=5
      p2: cover sequence (disable iff (x < 5) 1);

      // never passes, owing to disable iff
      p3: cover sequence (disable iff (x == 5) 1);
    end
    else begin
      // never passes
      p4: cover sequence (x == 5);

      // passes when reaching x=5
      p5: cover sequence (x == 4 ##1 x == 5);
    end
  end

endmodule
