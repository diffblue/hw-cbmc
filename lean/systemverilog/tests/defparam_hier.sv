// defparam (23.10.1) with hierarchical targets; each check module reports
// an elaboration error ($error, 20.11) if its parameter W does not have the
// expected value E.
module chk #(parameter int W = 1, parameter int E = 1);
  if (W != E) $error("W is not E");
  logic [W-1:0] v;
endmodule

// downwards through instances: a.b.c.P
module l3; chk #(.E(7)) c (); endmodule
module l2; l3 b (); endmodule
module down;
  l2 a ();
  defparam a.b.c.W = 7;
  // the hierarchical reference sees the specialization
  logic [$bits(a.b.c.v)-1:0] w;
  if ($bits(w) != 7) $error("w");
endmodule

// through generate loop and conditional blocks, and an array of instances
module gen;
  for (genvar i = 0; i < 3; i++) begin : g
    chk #(.E(i == 1 ? 5 : 1)) u ();
  end
  if (1) begin : gi
    chk #(.E(9)) u ();
  end
  chk #(.E(1)) ua [3:0] ();
  chk ub [3:0] ();
  defparam g[1].u.W = 5;
  defparam gi.u.W = 9;
  // only element 2 of ub has W = E = 4
  defparam ub[2].W = 4, ub[2].E = 4;
  // all elements of uc
  chk #(.E(3)) uc [0:1] ();
  defparam uc[0].W = 3, uc[1].W = 3;
  // an element of a two-dimensional array (constant_bit_select, A.9.3)
  chk ud [1:0][3] ();
  defparam ud[1][2].W = 8, ud[1][2].E = 8;
endmodule
module gen_wrap;
  gen x ();
  defparam x.g[2].u.E = 6, x.g[2].u.W = 6;
endmodule

// a defparam in a generate block that targets an instance below the block
module genblk_dp;
  for (genvar i = 0; i < 2; i++) begin : g
    l2 a ();
    defparam a.b.c.W = 7;
  end
endmodule

// two instances of a unit with different defparams are different
// specializations; the values are evaluated in the scope of the defparam
module pair #(parameter int K = 1);
  chk #(.E(2 * K)) s ();
  defparam s.W = 2 * K;
endmodule
module pairs;
  pair #(.K(3)) p3 ();
  pair #(.K(4)) p4 ();
  mid m1 (), m2 ();
  defparam m1.s.W = 11, m2.s.W = 12;
  defparam m1.s.E = 11, m2.s.E = 12;
endmodule
module mid; chk s (); endmodule

// upwards and absolute names, from another top-level module and from below
module top;
  chk #(.E(10)) m1 ();
  chk #(.E(20)) m2 ();
  deep d ();
endmodule
module annotate;
  defparam top.m1.W = 10, top.m2.W = 20;
endmodule
module deep;
  chk #(.E(30)) x ();
  deeper dd ();
endmodule
module deeper;
  // `deep` is the unit of an enclosing instance, `d` an instance in the
  // parent scope
  defparam deep.x.W = 3;
  defparam d.x.W = 30;
endmodule

// a defparam changes a parameter that controls a generate construct, and
// the generate block contains an instance that another defparam targets
module ctl #(parameter int N = 0);
  if (N == 3) begin : yes
    chk #(.E(6)) inner ();
  end else begin : no
    chk inner ();
  end
endmodule
module gen_ctl;
  ctl c ();
  defparam c.N = 3;
  defparam c.yes.inner.W = 6;
endmodule

// the last defparam of a parameter wins (23.10.1)
module last;
  chk #(.E(8)) u ();
  wrap w ();
  defparam u.W = 2;
  defparam w.u.W = 3;
  defparam last.u.W = 8;
  defparam w.u.W = 13;
endmodule
module wrap; chk #(.E(13)) u (); endmodule

// early resolution (23.10.4.2): m.n.p is the parameter of m1 when the
// defparam is resolved, before the generate block m exists
module m; m1 n (); endmodule
module m1;
  parameter p = 2;
  defparam m.n.p = 1;
  if (p == 1) begin : m
    m2 n ();
  end else $error("p is not 1");
endmodule
module m2;
  parameter p = 3;
  if (p != 3) $error("p of m2 is not 3");
endmodule
