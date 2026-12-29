module sub #(parameter Q = 1)(input clk);
  a: assert property (@(posedge clk) Q == 1);
endmodule

module cfg;
  // An upward name reference (1800-2017 23.8) in a defparam. The
  // defparams are only read by the typechecker of the module that
  // contains the defparam, so an entry for an instance elsewhere in
  // the hierarchy would be silently ignored, and is rejected instead.
  defparam top.s.Q = 4;
endmodule

module top(input clk);
  cfg c();
  sub s(clk);
endmodule
