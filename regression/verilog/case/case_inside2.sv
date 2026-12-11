module main(input [3:0] a);
  localparam logic [3:0] P = 4'b10x0;
  reg [1:0] b, c;

  // 1800-2017 12.5.4: an item matches only if inside yields 1.
  // P >= 0 and P <= 15 are x, so the range must not match
  always_comb
    case(P) inside
      [4'd0:4'd15]: b = 1;
      default b = 0;
    endcase

  // a >= 4'bx000 is x, so the range never matches
  always_comb
    case(a) inside
      [4'bx000:4'd15]: c = 1;
      default c = 0;
    endcase

  p1: assert final (b == 0);
  p2: assert final (c == 0);
  n1: assert final (b == 1); // must be REFUTED
  n2: assert final (c == 1); // must be REFUTED
endmodule
