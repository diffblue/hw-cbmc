// Immediate assumptions and assertions read the value of the latch from
// before the assignment, as they do for always_ff.
module main(input clk, input en, input [3:0] d);
  reg [3:0] q;
  always_latch
    if(en) begin
      assume(q != d);
      q = d;
    end
  n0: assert property (@(posedge clk) !en);
endmodule
