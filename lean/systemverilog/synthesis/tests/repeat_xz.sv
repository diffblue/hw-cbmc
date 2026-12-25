// A repeat statement whose count has x or z bits does not execute its
// body (12.7.2): the x and z bits of the count are not synthesized as 0.
module repeat_xz(output logic [7:0] a, b, c, d, e, f);
  localparam [1:0] P = 2'b1x;
  localparam [1:0] Q = 2'b10;
  always_comb begin
    a = 0; b = 0; c = 0; d = 0; e = 0; f = 0;
    repeat (2'b1x) a = a + 1;       // a literal with an x bit
    repeat (2'bz1) b = b + 1;       // a literal with a z bit
    repeat (P) c = c + 1;           // a parameter with an x bit
    repeat (2'b1x + 1) d = d + 1;   // an expression whose value is x
    repeat (Q) e = e + 1;           // known counts
    repeat (2'b10) f = f + 1;
  end
endmodule
