// Interface-based typedefs (6.18), interface ports that take the
// parameterization of the connected interface (25.3, 23.10), generic
// interface ports (25.3), and modport imports of subroutines (25.7).
interface bus_if #(parameter int W = 4);
  typedef logic [W-1:0] word_t;
  word_t data;
  function automatic word_t get(); return data; endfunction
  modport rd (input data, import get);
endinterface
module sink(bus_if p, bus_if.rd q);
  typedef p.word_t w_t;
  w_t x;
  initial x = p.data;
  wire [$bits(w_t)-1:0] y = q.get();
endmodule
module generic(interface a);
  initial a.data = '1;
endmodule
module top;
  bus_if #(8) b8();
  bus_if #(16) b16();
  sink s8(.p(b8), .q(b8));
  sink s16(.p(b16), .q(b16));
  generic g(b8);
endmodule
