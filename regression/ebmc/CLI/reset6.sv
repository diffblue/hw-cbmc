module top(input clk);

  reg [1:0] counter;

  always @(posedge clk) counter++;

  // The reset condition counter != 0 depends on the state only. Its
  // negation in every state after the first would constrain the state:
  // no path with more than two states satisfies it, as counter is
  // incremented, and every property would hold vacuously.
  initial assert property (@(posedge clk) counter != 0);

  assert property (@(posedge clk) counter != 3);

endmodule
