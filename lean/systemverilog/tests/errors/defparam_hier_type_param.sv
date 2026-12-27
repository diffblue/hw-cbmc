module sub #(parameter type T = int); T x; endmodule
module mid; sub s (); endmodule
module m;
  mid u ();
  defparam u.s.T = 2;
endmodule
