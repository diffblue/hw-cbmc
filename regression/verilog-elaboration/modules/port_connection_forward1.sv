// The connections of a gate and of a module instance refer to the members
// of an instance that is declared later.
module clkgen(input ref_clk);
  wire clk_out = ref_clk;
endmodule

module buffer(input i, output o);
  assign o = i;
endmodule

module main(input ref_clk, input a);
  wire o1, o2;
  and g(o1, a, gen.clk_out);
  buffer b(.i(gen.clk_out), .o(o2));
  clkgen gen(.ref_clk(ref_clk));

  p0: assert property (o1 == (a && ref_clk));
  p1: assert property (o2 == ref_clk);
  p2: assert property (o1 == a);
endmodule
