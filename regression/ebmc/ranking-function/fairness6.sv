// fairness5.sv, but in phase 1 the design waits for both rdy1 and rdy2 in
// the same cycle, which the fairness assumptions do not guarantee. The
// property does not hold.

module top(input clk, input rdy1, input rdy2);

  reg phase = 0;
  reg done = 0;

  always @(posedge clk) begin
    done <= 0;
    if(!phase && rdy1)
      phase <= 1;
    else if(phase && rdy1 && rdy2) begin
      phase <= 0;
      done <= 1;
    end
  end

  fair1: assume property (s_eventually rdy1);
  fair2: assume property (s_eventually rdy2);
  live: assert property (s_eventually done);

endmodule
