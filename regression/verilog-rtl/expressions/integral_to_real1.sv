module main(input c);

  // the conversion of integral values to real and shortreal, 1800-2017
  // 6.12.1; none of these is halfway between two values
  bit [63:0] a, b, d;
  bit signed [63:0] e, f;
  bit [79:0] g;
  bit signed [7:0] h;
  assign a = c ? 64'hffff_ffff_ffff_ffff : 0;
  assign b = c ? 64'h20_0000_0000_0003 << 2 | 1 : 1; // rounded up
  assign d = c ? 64'h1f_ffff_ffff_ffff : 3; // exact
  assign e = c ? 64'sh8000_0000_0000_0000 : -1;
  assign f = c ? -64'sd9007199254740991 : 64'sd1 << 62;
  assign g = c ? 80'd1 << 79 : 80'd1 << 60;
  assign h = c ? -128 : 127;

  real ra, rb, rd, re, rf, rg, rh;
  assign ra = a, rb = b, rd = d, re = e, rf = f, rg = g, rh = h;
  p0: assert final (ra == (c ? 18446744073709551616.0 : 0.0));
  p1: assert final (rb == (c ? 36028797018963984.0 : 1.0));
  p2: assert final (rd == (c ? 9007199254740991.0 : 3.0));
  p3: assert final (re == (c ? -9223372036854775808.0 : -1.0));
  p4: assert final (rf == (c ? -9007199254740991.0 : 4611686018427387904.0));
  p5: assert final (rg == (c ? 604462909807314587353088.0 : 1152921504606846976.0));
  p6: assert final (rh == (c ? -128.0 : 127.0));

  bit [31:0] i;
  assign i = c ? 32'hffff_ffff : 32'h0100_0000;
  shortreal si, sh;
  assign si = i, sh = h;
  p7: assert final (si == (c ? 4294967296.0 : 16777216.0));
  p8: assert final (sh == (c ? -128.0 : 127.0));

endmodule
