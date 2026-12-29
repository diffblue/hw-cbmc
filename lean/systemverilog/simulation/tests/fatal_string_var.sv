module top;
  string s = "the message";
  initial #1 $fatal(s);
endmodule
