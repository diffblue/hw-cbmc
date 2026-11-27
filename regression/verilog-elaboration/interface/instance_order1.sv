// The interface instance that c depends on is parameterized first, but its
// port connection refers to gen, which is declared between the two.
interface bus_if(input logic clk);
  logic req;
endinterface

module cpu(bus_if b);
  assign b.req = 1;
endmodule

module clkgen(input ref_clk);
  wire clk_out = ref_clk;
endmodule

module main(input ref_clk);
  cpu c(.b(bus));
  clkgen gen(.ref_clk(ref_clk));
  bus_if bus(.clk(gen.clk_out));

  p0: assert property (@(posedge ref_clk) bus.req);
  p1: assert property (@(posedge ref_clk) !bus.clk);
endmodule
