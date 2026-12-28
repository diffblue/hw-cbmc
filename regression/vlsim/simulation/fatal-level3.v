module top;
  integer k = 3;
  initial
    #1 $fatal(k, "message");
endmodule
