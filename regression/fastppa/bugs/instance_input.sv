module dff(input clk, input d, output reg q);
  always @(posedge clk) q <= d;
endmodule

module main(input clk, input [7:0] a, b, output [7:0] q);
  // the D inputs of the flip-flops are inputs of the netlist, connected
  // to a & b by constraints
  dff r[7:0](clk, a & b, q);
endmodule
