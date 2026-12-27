module sub; localparam int L = 1; endmodule
module mid; sub s (); endmodule
module m;
  mid u ();
  defparam u.s.L = 2;
endmodule
