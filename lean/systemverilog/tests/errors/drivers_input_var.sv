// 6.5: assignments to a variable declared as an input port are illegal
module m(input var logic a, input logic b);
  logic c;
  assign c = b;
  initial a = 1;
endmodule
