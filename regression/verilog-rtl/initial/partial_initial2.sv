// The bits of a latch that an initial block assigns have their initial
// value also if the other bits of the latch are not initialized.
module main(input clk, input en, input [3:0] d);

  reg [3:0] l;
  initial l[1:0] = 2'b11;
  always @* if(en) l = d;

  initial p0: assert property (@(posedge clk) !en |-> l[1:0] == 2'b11);

  // the other bits are unconstrained
  initial n0: assert property (@(posedge clk) !en |-> l[3:2] == 0);

endmodule
