// The design waits for rdy1 and then for rdy2; the property needs both
// fairness assumptions.

module top(input clk, input rdy1, input rdy2);

  reg phase = 0; // 0: waits for rdy1, 1: waits for rdy2
  reg done = 0;

  always @(posedge clk) begin
    done <= 0;
    if(!phase && rdy1)
      phase <= 1;
    else if(phase && rdy2) begin
      phase <= 0;
      done <= 1;
    end
  end

  fair1: assume property (s_eventually rdy1);
  fair2: assume property (s_eventually rdy2);
  live: assert property (s_eventually done);

endmodule
