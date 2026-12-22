// Interfaces that are not synthesized: an interface port of the top
// module, an unconnected interface port, a virtual interface; a clocking
// block in an interface is ignored.
interface simple_if (input logic clk);
  logic [3:0] a;
  clocking cb @(posedge clk); endclocking
endinterface

module sub (simple_if s, output logic [3:0] o);
  assign o = s.a;
endmodule

module top (simple_if p, input logic clk, input logic [3:0] x, output logic [3:0] y, z, v);
  simple_if si(.clk(clk));
  virtual simple_if vi;
  assign si.a = x;
  sub s1(.s(si), .o(y));
  sub s2(.o(z));
  assign v = p.a;
endmodule
