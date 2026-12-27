module leaf; logic r; endmodule
module top;
  leaf u ();
  logic x;
  initial x = u.nosuch;
endmodule
