module m (input logic c);
  initial $display("%p", c ? '{1, 2} : '{3, 4});
endmodule
