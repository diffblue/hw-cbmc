// A default clocking (14.12) and a default disable iff (16.15) apply to
// all concurrent assertions of their scope and of its generate blocks,
// also to those that precede the declaration.
module tb;
  logic clk = 0;
  logic bad1 = 0, bad2 = 0, rst1 = 0, rst2 = 0;
  always #5 clk = ~clk;

  // The clock ticks at 5, 15, 25, ...; bad1 and rst1 are sampled as 1 at
  // 25 and 35, bad2 and rst2 at 55.
  initial begin
    #20 bad1 = 1; rst1 = 1;
    #20 bad1 = 0; rst1 = 0;
    #10 bad2 = 1; rst2 = 1;
    #10 bad2 = 0; rst2 = 0;
    #20 $finish;
  end

  a0: assert property (!bad1);                   // disabled by rst1
  a1: assert property (!bad2);                   // fails at 55
  a2: assert property (disable iff (0) !bad1);   // fails at 25 and 35

  if (1) begin : g
    a3: assert property (!bad1);                 // disabled by rst1
    a4: assert property (!bad2);                 // fails at 55
  end

  if (1) begin : own
    a5: assert property (!bad1);                 // fails at 25 and 35
    a6: assert property (!bad2);                 // disabled by rst2
    // overrides the default of the module in this block
    default disable iff (rst2);
  end

  default clocking cb @(posedge clk); endclocking
  default disable iff (rst1);
endmodule
