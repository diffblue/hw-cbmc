// A net and a variable whose bits are driven in parts (6.5): disjoint
// part-selects of the net y by continuous assignments, the output port
// of an instance (23.3.3) and a gate; disjoint bits of the variable r
// by a register on each edge of the clock and a latch.  Each part is a
// driver of its own.
module inv2(input logic [1:0] i, output logic [1:0] o);
  assign o = ~i;
endmodule
module partdrv(input logic clk, en, input logic [7:0] a,
               output wire [7:0] y, output logic [7:0] r);
  assign y[1:0] = a[1:0];
  inv2 u(.i(a[3:2]), .o(y[3:2]));
  assign y[7:5] = a[7:5] + 3'd1;
  xor (y[4], a[4], a[0]);
  always @(posedge clk) r[3:0] <= a[3:0];
  always @(negedge clk) r[7:6] <= a[7:6];
  always_latch if (en) r[5:4] = a[5:4];
endmodule
