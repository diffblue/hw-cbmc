// System functions at run time (20.5-20.9, 20.15): $countones, $onehot,
// $onehot0, $isunknown and $countbits with x and z bits; $clog2; the array
// query functions of a queue and a dynamic array ($left is 0, $right is
// $size-1, so $increment is -1, 20.7); $bits of a string (its current
// length, 20.6.2); conversions between integers, reals and bits (20.5);
// real math functions (20.8); $signed/$unsigned; $sformatf; $urandom_range.
module tb;
  logic [7:0] v = 8'b0010_1100;
  logic [3:0] u = 4'b1x0z;
  int q[$];
  int d[];
  string s = "hello";
  real r;
  int i;
  initial begin
    q = '{1, 2, 3};
    d = new[5];
    $display("%0d %0d %0d %0d", $countones(v), $onehot(v), $onehot0(v), $isunknown(v));
    $display("%0d %0d %0d", $onehot(8'b0001_0000), $onehot0(8'd0), $isunknown(u));
    $display("%0d %0d %0d", $countbits(u, 1'b1), $countbits(u, 1'bx, 1'bz), $countbits(v, 1'b0));
    $display("%0d %0d %0d %0d", $clog2(v), $clog2(1), $clog2(0), $clog2(257));
    $display("%0d %0d %0d", $size(q), $left(q), $right(q));
    $display("%0d %0d %0d %0d", $size(d), $high(d), $low(d), $increment(d));
    $display("%0d %0d", $bits(s), $bits(v));
    r = $itor(-7);
    $display("%f %0d %0d", r, $rtoi(-3.75), $rtoi(3.75));
    $display("%h", $realtobits(1.5));
    $display("%f", $bitstoreal(64'h4004000000000000));
    $display("%h", $shortrealtobits(2.0));
    $display("%f", $bitstoshortreal(32'h3fc00000));
    $display("%f %f %f %f", $sqrt(16.0), $floor(-2.5), $ceil(-2.5), $pow(2.0, 10));
    $display("%f %f %f", $ln(1.0), $log10(1000.0), $exp(0.0));
    $display("%f %f %f", $hypot(3.0, 4.0), $atan2(0.0, 1.0), $sin(0.0));
    $display("%0d", $signed(4'b1100) < 0);
    $display("%0d", $unsigned(-1) > 0);
    $display("[%s]", $sformatf("%0d-%h-%b", 10, 8'hab, 3'b101));
    i = $urandom_range(5, 5);
    $display("%0d", i);
    i = $urandom_range(3, 7);
    $display("%0d", i >= 3 && i <= 7);
  end
endmodule
