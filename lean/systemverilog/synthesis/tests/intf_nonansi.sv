// Interface ports of a non-ANSI module (A.2.1.2), an interface with an
// interface port, and an upward hierarchical reference into an interface
// instance (23.8).
interface simple_if;
  logic [3:0] a;
  logic [3:0] b;
  modport m (input a, output b);
endinterface

interface wrap_if (simple_if s);
  logic [3:0] twice;
  assign twice = s.a + s.a;
endinterface

module nonansi (s, o);
  simple_if.m s;
  output logic [3:0] o;
  assign s.b = ~s.a;
  assign o = s.b;
endmodule

module top (input logic [3:0] x, output logic [3:0] y, z, t);
  simple_if si();
  wrap_if w(.s(si));
  assign si.a = x;
  nonansi n(.s(si), .o(y));
  assign z = top.si.b;
  assign t = w.twice;
endmodule
