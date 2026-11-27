// As instance_order1, for an element of an array of interface instances.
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
  cpu c(.b(bus[0]));
  clkgen gen(.ref_clk(ref_clk));
  bus_if bus[0:1](.clk(gen.clk_out));

  p0: assert property (@(posedge ref_clk) bus[0].req);
  p1: assert property (@(posedge ref_clk) !bus[0].clk);
endmodule
