// a missing module in the selected generate block is an error (27.5)
module top #(parameter TARGET = "XILINX") (input i, output o);
  if (TARGET == "XILINX") begin : g_xilinx
    BUFG bufg_inst (.I(i), .O(o));
  end else begin : g_generic
    assign o = i;
  end
endmodule
