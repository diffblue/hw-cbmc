module top;
  logic [64:0] v, q, r;
  logic [63:0] d;
  logic signed [95:0] s, t;
  initial begin
    // divisors whose most significant 32-bit digit has all bits set
    v = 65'h1ffffffffffffffff;
    d = 64'hffffffffffffffff;
    q = v / d;
    r = v % d;
    $display("q = %d, r = %d", q, r);
    r = v % 64'hfffffffffffffffe;
    $display("r = %d", r);

    // signed operands: the quotient is truncated towards zero,
    // the remainder has the sign of the first operand
    s = 96'h1_0000_0000_0000_0005;
    s = 0 - s;
    t = 96'hffff_ffff;
    t = s / t;
    $display("t = %d", t);
    t = 96'hffff_ffff_ffff_ffff;
    t = s % t;
    $display("t = %d", t);
  end
endmodule
