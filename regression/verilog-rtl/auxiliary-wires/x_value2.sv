module main(input [7:0] a, b, output reg u, v);

  reg [11:0] t;

  // The value of t is a concatenation of a large value and x.
  always_comb begin
    t = {(a + b) * (a - b) + (a ^ b) * (a | b) + (a & b) * (a + 1) +
         (b + 2) * (a + 3) + (b + 4) * (a + 5) + (b + 6) * (a + 7) +
         (b + 8) * (a + 9) + (b + 10) * (a + 11), 4'bx};
    u = ((^t) === 1'bx);
    v = (t[11:4] == 8'((a + b) * (a - b) + (a ^ b) * (a | b) +
         (a & b) * (a + 1) + (b + 2) * (a + 3) + (b + 4) * (a + 5) +
         (b + 6) * (a + 7) + (b + 8) * (a + 9) + (b + 10) * (a + 11)));
  end

  p0: assert final (u);
  p1: assert final (v);

endmodule
