// Interface ports take the parameterization of the connected interface
// instance (25.3, 23.10); interface-based typedefs (6.18); generic
// interface ports (25.3).
interface bus_if #(parameter int W = 4);
  typedef logic [W-1:0] word_t;
  logic [W-1:0] a;
endinterface
module sub(bus_if f);
  typedef f.word_t w_t;
  w_t x;
  initial begin
    #1 f.a = '1;
    x = f.a;
    #1 $display("%0d %0d %b", $bits(f.a), $bits(x), f.a);
  end
endmodule
module gen(interface g);
  initial #3 $display("%0d %b", $bits(g.a), g.a);
endmodule
module top;
  bus_if #(8) one();
  bus_if two();
  sub s1(.f(one));
  sub s2(.f(two));
  gen g1(one);
endmodule
