// A latch whose block also writes another variable that reads the latch.
module main(input clk, input en, input [3:0] d);
  reg [3:0] q, r;
  always @(en or d or q)
    if(en) begin
      q <= d;
      r <= q;
    end
  p0: assert property (@(posedge clk) en |-> r == d);
  n0: assert property (@(posedge clk) en |-> r == $past(d));
endmodule
