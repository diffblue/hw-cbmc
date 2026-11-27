// The port connection of the interface instance refers to the instance c,
// which is parameterized after it, since c is bound to it.
interface bus_if(input logic clk);
  logic req;
endinterface

module cpu(bus_if b, output x);
  assign b.req = 1;
  assign x = 0;
endmodule

module main(input ref_clk);
  cpu c(.b(bus), .x());
  bus_if bus(.clk(c.x));

  p0: assert property (@(posedge ref_clk) bus.req);
  p1: assert property (@(posedge ref_clk) bus.clk);
endmodule
