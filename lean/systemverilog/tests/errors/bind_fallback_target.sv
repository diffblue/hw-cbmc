// a target instance in a generate block whose condition the constant
// evaluator cannot compute is not supported
module chk; endmodule
module leaf; endmodule
module top;
  localparam string S = "12";
  if (S.atoi() == 12) begin : g
    leaf u();
  end
endmodule

bind top.g.u chk c();
