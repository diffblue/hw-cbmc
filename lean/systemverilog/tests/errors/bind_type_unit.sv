// a type name that is the value of a type parameter is visible in the
// scope of the directive and in the target scope (23.11): a type of the
// compilation-unit scope is not visible in the target scope
typedef logic [3:0] ut;
module chk #(parameter type T = logic) (); endmodule
module tgt; endmodule
module top; tgt t (); endmodule
bind tgt chk #(.T(ut)) c ();
