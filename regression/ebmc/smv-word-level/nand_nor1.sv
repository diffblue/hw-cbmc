module main(input a, input b, input [3:0] x, input [3:0] y);
  wire n1, n2, r1;
  wire [3:0] w1, w2;
  nand g1(n1, a, b);
  nor g2(n2, a, b);
  nand g3(r1, a);          // one input
  assign w1 = ~(x & y);
  assign w2 = {x};         // concatenation with one operand
  p0: assert final (n1 == !(a && b) && n2 == !(a || b) && r1 == !a);
  p1: assert final (w2 == x);
endmodule
