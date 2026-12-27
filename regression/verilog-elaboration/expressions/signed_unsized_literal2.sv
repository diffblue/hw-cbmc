module main;

  // The digits of a based literal without a size are padded with zeros to
  // at least 32 bits, or with x/z when the leftmost digit is x/z.  The s does
  // not affect the bit pattern, only its interpretation (1800-2017 5.7.1).

  // base in upper case, underscores, white space
  p0: assert final ('SB1 === 32'h1);
  p1: assert final ('sO 7_7 === 32'h3f);
  p2: assert final ('SH 8_f === 32'h8f);

  // the sign bit is bit 31, or the leftmost digit when there are more bits
  p3: assert final ('sh80000000 < 0);
  p4: assert final ('sd4294967295 == -1);
  p5: assert final ('sb11111111111111111111111111111111 == -1);
  p6: assert final ('sh8000000 > 0);
  p7: assert final ('sh1_0000_0000 === 36'h1_0000_0000);
  p8: assert final (-'sh8 == -8);

  // x and z
  p9: assert final ('sbx1 === 32'bx1);
  p10: assert final ('shz0 === 32'hz0);
  p11: assert final ('sh?0 === 32'hz0);
  p12: assert final ('sb1x === 32'b1x);
  p13: assert final ('shfx === 32'h0000_00fx);

  // sign extension in a signed context
  p14: assert final (('shffffffff + 64'sd0) === 64'hffff_ffff_ffff_ffff);
  p15: assert final (('shff + 64'sd0) === 64'hff);
  p16: assert final (('shx0 | 64'sd0) === 64'hxxxx_xxxx_xxxx_xxx0);

  // zero extension in an unsigned context (1800-2017 11.8.2)
  p17: assert final (('shffffffff + 64'd0) === 64'h0000_0000_ffff_ffff);
  p18: assert final (('shff + 64'd0) === 64'hff);
  p19: assert final (('shx0 | 64'd0) === 64'hxxxx_xxxx_xxxx_xxx0);

  // a leftmost x/z is extended beyond 32 bits
  wire [63:0] u = 64'hffff_ffff_0000_0001;
  p26: assert final (u ==? 'sb?1);
  p27: assert final (u inside {'sb?1});

  // assignments
  wire signed [63:0] w1 = 'sh8, w2 = 'sh80000000;
  p20: assert final (w1 == 8);
  p21: assert final (w2 === 64'hffff_ffff_8000_0000);

  // with a size
  p22: assert final (4'sb1 == 1);
  p23: assert final (4'shf == -1);

  // a literal with a size is not extended beyond it
  p28: assert final ((8'd? | 64'd0) === 64'h0000_0000_0000_00xx);
  p29: assert final ((8'dx | 64'd0) === 64'h0000_0000_0000_00xx);
  p30: assert final ((8'dz | 64'd0) === 64'h0000_0000_0000_00xx);

  // these do not hold
  p24: assert final ('sh8 < 0);
  p25: assert final (('shffffffff + 64'd0) == 64'hffff_ffff_ffff_ffff);

endmodule
