// Two variables that read each other's previous value. The latch must
// not constrain the enable, hence n0 fails.
module main(input clk, input en);
  reg [3:0] a, b, t;
  always_latch
    if(en) begin
      t = a;
      a = b + 1;
      b = t + 1;
    end
  n0: assert property (@(posedge clk) !en);
  p0: assert property (@(posedge clk) ##1 en |-> a == $past(b) + 4'd1);
  p1: assert property (@(posedge clk) ##1 en |-> b == $past(a) + 4'd1);
endmodule
