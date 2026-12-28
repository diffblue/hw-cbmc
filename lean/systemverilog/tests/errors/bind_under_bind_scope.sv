// a directive with a target scope binds into all instances of `ff`; one
// of them, main.m.f, is below the instance main.m that another directive
// creates, so the directive binds underneath that bind instantiation,
// which 23.11 makes an error (it does not distinguish a target scope from
// a target instance)
module ff (input d); endmodule
module ff_chk (input d); endmodule
module mon (input x); ff f (x); endmodule
module main (input x);
  ff f0 (x);
endmodule
bind main mon m (x);
bind ff ff_chk c (d);
