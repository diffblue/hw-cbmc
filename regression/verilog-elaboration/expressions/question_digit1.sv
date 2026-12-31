module main;

  // 1800-2017 5.7.1: ? is an alternative for z in based literals.
  // The descriptions of the properties show the digit that was written.

  // ? and z in one literal
  p0: assert final (8'b1?0z_x?z1 === 8'b1z0?_xz?1);

  // octal and hexadecimal digits
  p1: assert final (9'o?z7 === 9'oz?7);
  p2: assert final (12'h?zx === 12'hz?x);
  p3: assert final (4'sh? === 4'shz);

  // the leftmost digit is extended, or truncated
  p4: assert final (8'h? === 8'hz);
  p5: assert final (6'h?f === 6'hzf);
  p6: assert final (4'b?1 === 4'bz1);

  // decimal
  p7: assert final (8'd? === 8'dz);
  p8: assert final ('d? === 'dz);

  // ? and z are the same wildcard
  p9: assert final (4'b1010 ==? 4'b1?z0);
  p10: assert final (4'b1010 inside {4'b1?z0});
  p11: assert final (!(4'b1011 inside {4'b1?z0}));

endmodule
