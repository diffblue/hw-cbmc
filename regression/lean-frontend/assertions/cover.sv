// Cover statements, their path conditions and their instances
module main(input clk);
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;

  // An immediate cover statement is evaluated when it is executed
  // (1800-2017 16.3).
  always @(posedge clk) begin
    if (x == 12)
      c0: cover (x == 12);                    // not reached within the bound
    if (x == 5) begin
      c1: cover (x == 5);                     // covered
      c2: cover (x == 3);                     // not covered
    end
  end

  // A procedural concurrent cover statement has an attempt when the
  // procedure reaches it (16.14.6).
  always @(posedge clk) begin
    if (x == 5) begin
      c3: cover property (x == 5);            // covered
      c4: cover property (x == 3);            // not covered
      c5: cover property (x == 5 ##1 x == 6); // covered
      c6: cover property (x == 5 ##1 x == 7); // not covered
      c7: cover sequence (x == 3);            // not covered
    end
    else
      c8: cover property (x == 5);            // not covered
  end

  // A cover statement in a loop is covered if one of its instances is.
  always @(posedge clk)
    for (int i = 0; i < 2; i++) begin
      c9: cover (x == 6 + i);                 // covered
      c10: cover property (x == 6 + i);       // covered
      if (x == i)
        c11: cover (x == 9);                  // not covered
    end
endmodule
