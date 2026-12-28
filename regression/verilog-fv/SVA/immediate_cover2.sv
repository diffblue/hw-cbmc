module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // An immediate cover statement is only evaluated when it is executed
  // (1800-2017 16.3).
  always @(posedge clk) begin
    if(x < 0)
      p0: cover(x == 5); // never passes

    if(x == 5) begin
      p1: cover(x == 5); // passes when reaching x=5
      p2: cover(x == 3); // never passes
    end
  end

endmodule
