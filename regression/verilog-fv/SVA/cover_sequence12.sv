module main(input clk);

  reg [2:0] x = 0;

  always_ff @(posedge clk)
    if(x < 6)
      x++;

  default disable iff (x == 3);

  // These have a single cycle, and hence, are supported by the BDD engine.
  p0: cover sequence (x == 2);
  p1: cover sequence (x == 3);
  p2: cover sequence (disable iff (x == 2) x == 3);

endmodule
