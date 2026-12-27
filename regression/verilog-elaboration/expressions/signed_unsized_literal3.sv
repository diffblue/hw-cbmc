module main(input [31:0] x);

  // Signed based literals without a size (1800-2017 5.7.1) in parameters,
  // ranges and case items.
  parameter P = 'sh8;
  parameter signed [63:0] Q = 'shf;
  wire ['sh8:'sb1] v;

  p0: assert final (P == 8);
  p1: assert final (Q == 15);
  p2: assert final ($bits(v) == 8 && $left(v) == 8 && $right(v) == 1);

  reg [1:0] c;

  always_comb
    case(x)
      'sb1: c = 1;
      'shf: c = 2;
      'shffffffff: c = 3;
      default: c = 0;
    endcase

  p3: assert property (c == 1 iff x == 1);
  p4: assert property (c == 2 iff x == 15);
  p5: assert property (c == 3 iff x == 32'hffffffff);

  // this does not hold
  p6: assert property (x == 32'hffffffff |-> c == 1);

endmodule
