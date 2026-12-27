// Interface ports of non-ANSI modules (A.2.1.2, 25.3, 25.5): `I x;` and
// `I.mp x;` declarations in the body, for port identifiers without a
// direction declaration.
interface nb_if #(parameter int W = 4);
  logic [W-1:0] a, b;
  modport m (input a, output b);
endinterface

module nb_sub (s, t, o);
  nb_if.m s;
  nb_if t;
  output logic [3:0] o;
  assign s.b = ~s.a;
  assign o = t.a ^ s.b;
endmodule

module nb_top (input logic [3:0] x, output logic [3:0] y);
  nb_if i1(), i2();
  assign i1.a = x;
  assign i2.a = 4'h5;
  nb_sub u(.s(i1), .t(i2), .o(y));
endmodule
