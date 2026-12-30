// As instance_order1, with the interface port connected by a wildcard.
interface bus_if(input logic clk);
  logic req;
endinterface

module cpu(bus_if bus);
  assign bus.req = 1;
endmodule

module clkgen(input ref_clk);
  wire clk_out = ref_clk;
endmodule

module main(input ref_clk);
  cpu c(.*);
  clkgen gen(.ref_clk(ref_clk));
  bus_if bus(.clk(gen.clk_out));

  p0: assert property (@(posedge ref_clk) bus.req);
  p1: assert property (@(posedge ref_clk) !bus.clk);
endmodule
