// What the instantiation of a bind directive sees in its target scope
// (23.11): the declarations of the target scope and the names imported
// into it, also a wildcard import candidate that a reference of the
// target scope has imported (`used`), and a package item by its scoped
// name (`pk::w`).  It does not see the compilation-unit scope and the
// wildcard import candidates that are not imported (`cand`): `.*` does
// not connect the ports `cand` and `unit_v`, which stay unconnected
// (23.3.2.4), and an instance may have the name of such a candidate, which
// it hides (26.3).  A name in a generate block of the target scope is not
// a name of the target scope (`inner`).  The type name `pair_t`, the value
// of a type parameter, denotes the same type in the scope of the directive
// and in the target scope (both import it from `pk`).
package pk;
  typedef struct packed { logic [3:0] hi, lo; } pair_t;
  logic [7:0] used = 8'd5, cand = 8'd6, w = 8'd7;
endpackage

logic [7:0] unit_v = 8'd8;

module chk #(parameter type T = logic) (input logic [7:0] used, input logic [7:0] cand,
    input logic [7:0] unit_v, input logic [7:0] w, input T t);
  initial #1 $display("%m: used=%0d cand=%h unit_v=%h w=%0d t=%h bits=%0d",
                      used, cand, unit_v, w, t, $bits(T));
endmodule

module tgt;
  import pk::*;
  logic [7:0] q = used;
  pair_t t = '{hi: 4'h1, lo: 4'h2};
  if (1) begin : g
    logic inner;
  end
endmodule

module top;
  import pk::pair_t;
  tgt t ();
  bind tgt chk #(.T(pair_t)) c1 (.*, .w(pk::w));
  bind tgt chk cand (.used(used), .cand(8'd1), .unit_v(8'd2), .w(8'd3), .t(1'b1));
  bind tgt chk inner (.used(used), .cand(8'd1), .unit_v(8'd2), .w(8'd3), .t(1'b0));
endmodule
