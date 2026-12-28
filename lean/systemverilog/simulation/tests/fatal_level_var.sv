module top;
  int k = 3;
  initial #1 $fatal(k, "message");
endmodule
