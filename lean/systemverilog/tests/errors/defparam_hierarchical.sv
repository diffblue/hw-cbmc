module sub; parameter int W = 1; endmodule
module mid; sub s (); endmodule
module m;
  mid u ();
  defparam u.t.W = 2;
endmodule
