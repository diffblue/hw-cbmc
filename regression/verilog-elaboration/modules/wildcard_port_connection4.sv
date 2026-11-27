// The output port q of the instance q has the name of the instance. The
// wildcard connection does not bind it to the instance, which only
// interface ports are bound to.
module dff(input d, output q);
  assign q = d;
endmodule

module main;
  wire d = 1;
  dff q(.*);

  p0: assert final (q.q == 1);
  p1: assert final (q.q == 0);
endmodule
