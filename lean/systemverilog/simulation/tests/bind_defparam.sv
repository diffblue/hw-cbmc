// Defparams and bound instances (23.11, 23.10.1).  A defparam in or below
// an instance created by a bind directive changes the parameters in that
// instance: `inner.P` from the bound module, and, by an upward name,
// `c.inner.Q` from a module below it.  A defparam outside of the bound
// instance may change a parameter in it (`t.c.inner.R`): 23.11 only
// restricts the defparams below the instance.  The target's own `l` keeps
// its values.
module leaf #(parameter int P = 1, Q = 1, R = 1) ();
  initial #1 $display("%m P=%0d Q=%0d R=%0d", P, Q, R);
endmodule
module sub (); defparam c.inner.Q = 9; endmodule
module chk ();
  leaf inner ();
  sub s ();
  defparam inner.P = 5;
endmodule
module tgt (); leaf l (); endmodule
module top;
  tgt t ();
  defparam t.c.inner.R = 3;
endmodule
bind tgt chk c ();
