module sub; parameter int W = 1; endmodule
module m;
  sub u ();
  defparam nosuch.u.W = 1;
endmodule
