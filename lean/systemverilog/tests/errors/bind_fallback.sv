// a bind directive in a generate block whose condition the constant
// evaluator cannot compute is not supported
module chk; endmodule
module leaf; endmodule
module top;
  localparam string S = "12";
  leaf u();
  if (S.atoi() == 12) begin : g
    bind leaf chk c();
  end
endmodule
