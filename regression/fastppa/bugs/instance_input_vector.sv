module sub(input clk, input en, input [1:0] d, output reg [1:0] q);
  always @(posedge clk) if(en) q <= d;
endmodule

module main(input clk, input [1:0] a, output [1:0] q);
  // The inputs of the instance are inputs of the netlist. The two bits
  // of d are connected to a by the conjunction of two equalities, and
  // en to 1 by the literal of en itself.
  sub u(.clk(clk), .en(1'b1), .d(a), .q(q));
endmodule
