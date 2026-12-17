module sub; localparam int L = 1; endmodule
module m;
  sub u ();
  defparam u.L = 2;
endmodule
