// a type name that is the value of a type parameter is visible in the
// scope of the directive (23.11): `tt` is declared in the target scope
// only
module chk #(parameter type T = logic) (); endmodule
module tgt; typedef logic [3:0] tt; endmodule
module top;
  tgt t ();
  bind tgt chk #(.T(tt)) c ();
endmodule
