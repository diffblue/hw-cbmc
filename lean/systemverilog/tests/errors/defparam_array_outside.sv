// 23.10.1: a defparam in an instance of an array of instances cannot
// change a parameter outside of that instance
module sub; parameter int W = 1; endmodule
module elem; defparam top.s.W = 2; endmodule
module top;
  sub s ();
  elem c [1:0] ();
endmodule
