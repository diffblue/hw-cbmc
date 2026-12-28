module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // A cover property statement whose property has more than one cycle, in a
  // branch of an if statement (1800-2017 16.14.6).
  always @(posedge clk)
    if(x == 5) begin
      p0: cover property (x == 5 ##1 x == 6); // passes when reaching x=6
      p1: cover property (x == 5 ##1 x == 7); // never passes
      p2: cover property (x == 3 ##1 x == 4); // never passes
    end

endmodule
