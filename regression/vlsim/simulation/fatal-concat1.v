module top;
  integer q = 15;
  initial
    #1 $fatal({"q is ", "%0d"}, q);
endmodule
