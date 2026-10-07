module main(input [2:0] op, input [7:0] a, output reg [3:0] ones, zeros,
  output reg unknown);

  reg [7:0] t;

  // The value of t is large, and is named by an auxiliary wire.
  always_comb begin
    case(op)
      0: t = a + 1;
      1: t = a - 1;
      2: t = a & 8'h0f;
      3: t = a | 8'h0f;
      4: t = a ^ 8'h0f;
      5: t = a << 1;
      6: t = ~a;
      default: t = a;
    endcase
    ones = $countones(t);
    zeros = $countbits(t, '0);
    unknown = $isunknown(t);
  end

  p0: assert final (op == 7 && a == 3 -> ones == 2);
  p1: assert final (ones + zeros == 8);
  p2: assert final (!unknown);

endmodule
