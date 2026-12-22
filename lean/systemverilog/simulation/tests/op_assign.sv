// Assignment operators (11.4.1): a op= b is a = a op b, with the operand
// types of that expression (an unsigned target with a negative int operand
// is unsigned arithmetic), signed / and % of bytes, arithmetic and logical
// shifts, bitwise operators with x, real operands (the result is rounded to
// the integer target, 6.12.2), part-selects, indexed part-selects, elements
// of arrays and queues and members of packed structures as targets, and
// assignment operators inside expressions (11.3.6).
module tb;
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } p_t;
  logic [7:0] u;
  byte b;
  int i, k;
  real r;
  logic [15:0] v;
  int arr [4];
  int q [$];
  p_t s;
  logic [3:0] x4;
  initial begin
    u = 200; u /= -2; $display("%0d", u);
    u = 200; u += -1; $display("%0d", u);
    b = -7; b %= 3; $display("%0d", b);
    b = -7; b /= 2; $display("%0d", b);
    b = 100; b *= 3; $display("%0d", b);
    i = -16; i >>>= 2; $display("%0d", i);
    i = -16; i >>= 28; $display("%0d", i);
    i = 3; i <<<= 4; $display("%0d", i);
    u = 8'h80; u >>>= 1; $display("%h", u);
    u = 8'h0f; u &= 8'h3c; $display("%h", u);
    u |= 8'hc0; $display("%h", u);
    u ^= 8'hff; $display("%h", u);
    r = 1.5; r *= 2; r -= 0.5; r /= 2; $display("%f", r);
    r += 1; $display("%f", r);
    i = 1; i += 2.6; $display("%0d", i);
    i = 10; i -= 2.5; $display("%0d", i);
    v = 16'h1234;
    v[3:0] += 4'hf; $display("%h", v);
    k = 4;
    v[k +: 4] ^= 4'hf; $display("%h", v);
    v[15 -: 8] -= 1; $display("%h", v);
    v[0] |= 1'b1; $display("%h", v);
    arr = '{1, 2, 3, 4};
    arr[2] *= 3; $display("%0d", arr[2]);
    arr[k - 1] <<= 2; $display("%0d", arr[3]);
    q = '{5, 6};
    q[1] -= 10; $display("%0d", q[1]);
    s = 8'h5a;
    s.hi += 1; $display("%h", s);
    s.lo -= 4'hb; $display("%h", s);
    x4 = 4'b1x01; x4 += 1; $display("%b", x4);
    x4 = 4'b1x01; x4 &= 4'b0011; $display("%b", x4);
    i = 7;
    k = (i += 3) * 2; $display("%0d %0d", i, k);
    k = (i -= 1); $display("%0d %0d", i, k);
  end
endmodule
