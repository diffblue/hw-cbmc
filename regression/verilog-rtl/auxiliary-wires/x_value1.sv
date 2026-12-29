module main(input [2:0] op, input [7:0] a, output reg u, z);

  reg [7:0] t;

  // The value of t is large, and may be x.
  always_comb begin
    case(op)
      0: t = a + 1;
      1: t = a - 1;
      2: t = a & 8'h0f;
      3: t = a | 8'h0f;
      4: t = a ^ 8'h0f;
      5: t = a << 1;
      6: t = ~a;
      default: t = 'x;
    endcase
    u = (t === 'x);
    z = (t == 0);
  end

  p0: assert final (op == 7 -> u);
  p1: assert final (op == 7 -> !z);
  p2: assert final (op != 7 -> !u);

endmodule
