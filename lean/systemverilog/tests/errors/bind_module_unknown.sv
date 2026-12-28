// the module, interface or program that a bind directive instantiates is
// not found; this is also the message for a checker (17), which is not
// supported (23.11)
module leaf; endmodule
module top;
  leaf u();
endmodule

bind leaf no_such_checker c();
