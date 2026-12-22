// Hierarchical references into a generate block of two instances of one
// module with different parameter values: each reference has the type of
// its own specialization (23.6, 27.6).
module sk #(parameter DW = 2) ();
  if (1) begin : LOGIC
    logic [DW-1:0] r;
  end
endmodule
module mid;
  sk #(.DW(2)) a ();
  sk #(.DW(8)) b ();
endmodule
module top;
  mid dut ();
  initial begin
    dut.a.LOGIC.r = '1;
    dut.b.LOGIC.r = '1;
    #1 $display("%0d %0d %b %b", $bits(dut.a.LOGIC.r), $bits(dut.b.LOGIC.r),
                dut.a.LOGIC.r, dut.b.LOGIC.r);
  end
endmodule
