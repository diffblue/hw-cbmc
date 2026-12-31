module main(input signed [3:0] a, b, input s);
  // a large value that reads reals, one of which is computed from x
  real t, u;
  logic r;
  always_comb begin
    t = $signed(a) > -2.5;
    if(($signed(s) - $itor(1'bz)) && (-t * (b * t)))
      u = (-0.5 - t) + (1.0 - 2.5);
    else
      u = t;
    r = (($itor(b[1:0]) * $rtoi(u)) && t) ? 1 : 0;
  end
  p: assert final (s || r == (t != 0 && b[1:0] != 0));
endmodule
