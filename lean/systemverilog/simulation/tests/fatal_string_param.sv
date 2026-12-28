module top;
  parameter string MSG = "the message";
  initial #1 assert (0) else $fatal(MSG);
endmodule
