module sub;
  specparam tRise = 5;
endmodule
module m;
  sub u ();
  defparam m.u.tRise = 2;
endmodule
