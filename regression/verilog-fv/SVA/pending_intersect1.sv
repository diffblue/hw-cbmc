// Pending match propagation through the SVA 'intersect' sequence operator.
// https://github.com/diffblue/hw-cbmc/issues/1763

module m(input logic clk, req, ack);
  logic val;
  assign val = ack;

  // ack[->2] intersect (1 ##[1:$] ack): both sides have pending matches
  // at the same time, and 'intersect' combines them.
  // The result must be a pending match, not a concrete match at the bound.
  // BUG: pending flag lost in sva_sequence_intersect -- produces a non-pending
  //      match that ##0 then spuriously evaluates.
  a1: assert property (
      @(posedge clk) req |=> (ack[->2] intersect (1 ##[1:$] ack)) ##0 (val == 1)
  );

  // The second and the third ack are never at the same time.  Hence, there
  // is no match, now or beyond the bound, once there are two acks.
  a2: assert property (
      @(posedge clk) req |=> (ack[->2] intersect ack[->3]) ##0 (val == 1)
  );

endmodule
