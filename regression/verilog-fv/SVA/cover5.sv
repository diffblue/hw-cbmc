module main(input clk);

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.14.6: there is only an attempt when the procedural code
  // reaches the statement.
  always @(posedge clk) begin
    if(x < 0)
      p0: cover property (x == 5); // never passes

    if(x == 5) begin
      p1: cover property (x == 5); // passes when reaching x=5
      p2: cover property (x == 3); // never passes
    end
    else
      p3: cover property (x == 5); // never passes
  end

  // the same as p2, as a cover sequence
  always @(posedge clk)
    if(x == 5)
      p4: cover sequence (x == 3); // never passes

endmodule
