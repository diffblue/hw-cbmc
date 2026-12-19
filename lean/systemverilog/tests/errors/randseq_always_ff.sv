// 9.2.2.4: an always_ff procedure shall contain one and only one event
// control; the code blocks of a randsequence (18.17) are part of it.
module top (input logic clk, output logic [3:0] q);
  always_ff @(posedge clk)
    randsequence ()
      s : { q <= q + 1; } | { @(negedge clk) q <= 0; };
    endsequence
endmodule
