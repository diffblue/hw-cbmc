module main(input [15:0] a, output reg [7:0] q);

  // q depends on itself; the read of q in the first iteration
  // is non-deterministic.
  always @* begin
    for(int i = 0; i < 16; i++)
      q = q + a[i];
  end

  // The inputs are not constrained.
  p0: assert final (a != 1);

endmodule
