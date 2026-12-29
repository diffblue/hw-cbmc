// the target instance of a bind directive is a generate block (23.11)
module chk; endmodule
module leaf; endmodule
module top;
  if (1) begin : g
    leaf u();
  end
  bind g chk c();
endmodule
