// a type name that is the value of a type parameter denotes matching
// types in the scope of the directive and in the target scope (23.11,
// 6.22.1): here two vector types of different widths
module chk #(parameter type T = logic) (); endmodule
module tgt; typedef logic [7:0] tt; endmodule
module top;
  typedef logic [3:0] tt;
  tgt t ();
  bind tgt chk #(.T(tt)) c ();
endmodule
