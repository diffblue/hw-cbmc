// Conditional compilation (IEEE 1800-2023 22.6)
`define example_def0 0
`define example_def1
module conditionals;
`ifdef (!example_def0)
  initial $display("not printed");
`endif
`ifdef (example_def0 && example_def1)
  initial $display("printed: && ");
`endif
`ifdef (example_def0 && example_def2)
  initial $display("not printed");
`elsif (!example_def0 || !example_def1)
  initial $display("not printed");
`else
  initial $display("printed: else");
`endif
`ifndef example_def2
  `ifdef (example_def2 -> undefined_macro)
  initial $display("printed: ->");
  `endif
`else
  "`endif" // `endif in a string and a comment do not count
`endif
  initial if (`ifdef example_def1 1 `else 0 `endif) $display("printed");
`undef example_def1
`ifdef example_def1
  initial $display("not printed");
`endif
`ifdef FROM_CMDLINE
  initial $display("FROM_CMDLINE = %d", `FROM_CMDLINE);
`endif
endmodule
