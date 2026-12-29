// an output of a bound instance drives a variable of the target scope
// like an instance of that scope (6.5)
module drv(output logic [3:0] v); assign v = 4'd1; endmodule
module leaf;
  logic [3:0] y;
  assign y = 4'd2;
endmodule
module top;
  leaf u();
endmodule

bind leaf drv d(.v(y));
