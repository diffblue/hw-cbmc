// A default disable iff applies to all concurrent assertions of its scope
// and of its generate blocks, whatever the position of the declaration
// (1800-2017 16.15).
module main(input clk);
  reg [3:0] x;
  initial x = 0;
  always @(posedge clk) x <= x + 1;

  p0: assert property (@(posedge clk) x != 3);                 // disabled
  p1: assert property (@(posedge clk) disable iff (0) x != 3); // fails
  p2: cover property (@(posedge clk) x == 3);                  // disabled

  always @(posedge clk)
    p3: assert property (x != 3);                              // disabled

  if (1) begin : g
    p4: assert property (@(posedge clk) x != 3);               // disabled
    p5: assert property (@(posedge clk) x != 4);               // fails
  end

  if (1) begin : own
    p6: assert property (@(posedge clk) x != 3);               // fails
    p7: assert property (@(posedge clk) x != 4);               // disabled
    // overrides the default of the module in this block
    default disable iff (x == 4);
  end

  generate
    if (1) begin : r
      p8: assert property (@(posedge clk) x != 3);             // disabled
    end
  endgenerate

  default disable iff (x == 3);
endmodule
