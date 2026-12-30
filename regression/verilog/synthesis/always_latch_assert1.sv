// Immediate assertions read the value of the latch from before
// the assignment.
module main(input clk, input en, input [3:0] d);
  reg [3:0] q;
  always_latch
    if(en) begin
      p0: assert(q == d);
      q = d;
    end
endmodule
