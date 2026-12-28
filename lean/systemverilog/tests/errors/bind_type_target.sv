// a type name that is the value of a type parameter is visible in the
// target scope (23.11): `tt` is declared in the scope of the directive
// only
module chk #(parameter type T = logic) (); endmodule
module tgt; endmodule
module top;
  typedef logic [3:0] tt;
  tgt t ();
  bind tgt chk #(.T(tt)) c ();
endmodule
