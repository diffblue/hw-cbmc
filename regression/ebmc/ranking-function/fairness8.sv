// The two phases of fairness5.sv, with an invariant assumption and with a
// counter in each phase, for three fairness assumptions.

module top(input clk, input rdy1, input rdy2, input rdy3, input stall);

  reg [3:0] cnt = 0;

  // waits for rdy1 above 8, for rdy2 above 4, and for rdy3 otherwise
  wire go = cnt > 8 ? rdy1 : cnt > 4 ? rdy2 : rdy3;

  always @(posedge clk)
    if(cnt == 0)
      cnt <= 12;
    else if(go && !stall)
      cnt <= cnt - 1;

  no_stall: assume property (!stall);
  fair1: assume property (s_eventually rdy1);
  fair2: assume property (s_eventually rdy2);
  fair3: assume property (s_eventually rdy3);
  live: assert property (s_eventually cnt == 0);

endmodule
