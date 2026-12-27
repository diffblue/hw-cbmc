module main;

  // 1800-2017 11.4.7: a -> b is equivalent to !a || b
  p0: assert final ((1'b0->1'bx)===1);
  p1: assert final ((1'b0->1'bz)===1);
  p2: assert final ((1'bx->1'b1)===1);
  p3: assert final ((1'bx->1'b0)===1'bx);
  p4: assert final ((1'b0->1'bx)===1'bx);

endmodule
