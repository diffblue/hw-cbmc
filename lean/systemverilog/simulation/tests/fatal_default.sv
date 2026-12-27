// $fatal with a message and no finish number: the implicit call of
// $finish has the default argument 1 and prints the time and location
// (20.10, 20.2).
module top;
  initial #2 $fatal("message only");
endmodule
