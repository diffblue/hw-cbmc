// the third iteration of the loop selects a block with a missing module
// (27.4, 27.5)
module top;
  for (genvar i = 0; i < 3; i++) begin : g
    if (i == 2) begin : g_last
      missing_cell c ();
    end
  end
endmodule
