module sub #(parameter type T = int); T x; endmodule
module m;
  sub u ();
  defparam u.T = 2;
endmodule
