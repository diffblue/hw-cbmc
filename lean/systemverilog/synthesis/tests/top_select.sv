// With --top, the units that are not instantiated by the selected top
// are not part of the design (23.3.1): `generic` is only valid with an
// override of its type parameter, and is not checked with its default.
module generic #(parameter type req_t = logic) (input req_t r, output logic o);
  assign o = r.valid;
endmodule

module sel (input logic [1:0] a, output logic y);
  assign y = ^a;
endmodule
