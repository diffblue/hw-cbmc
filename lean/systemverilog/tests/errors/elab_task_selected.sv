// an elaboration system task in a selected generate block (20.11)
module top #(parameter int W = 3) ();
  if (W % 2 != 0) begin : g_check
    $error("W must be even");
  end
endmodule
