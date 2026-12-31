// The new value of cnt is that from the previous state plus one,
// and q gets the new value of cnt.
module main(input clk, input en);
  reg [3:0] q, cnt;
  always_latch
    if(en) begin
      cnt = cnt + 1;
      q = cnt;
    end
  n0: assert property (@(posedge clk) en |-> q == cnt + 4'd1);
  p0: assert property (@(posedge clk) en |-> q == cnt);
  p1: assert property (@(posedge clk) ##1 en |-> cnt == $past(cnt) + 4'd1);
endmodule
