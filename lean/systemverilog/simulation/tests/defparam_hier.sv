// defparam with hierarchical targets (23.10.1): downwards through
// instances and generate blocks, two instances of one unit with different
// values, upward names, and a defparam that controls a generate construct.
module leaf;
  parameter int W = 1;
  logic [W-1:0] v;
  initial #1 $display("%m: W=%0d $bits(v)=%0d", W, $bits(v));
endmodule

module node;
  leaf l ();
endmodule

module ctl;
  parameter int N = 0;
  if (N == 2) begin : two
    leaf l ();
  end else begin : other
    leaf l ();
  end
endmodule

module up;
  // `top` is the unit of an enclosing instance; `n1` an instance of the
  // parent scope
  defparam top.n2.l.W = 22;
  defparam n1.l.W = 21;
endmodule

module top;
  node n1 (), n2 ();
  for (genvar i = 0; i < 2; i++) begin : g
    node n ();
  end
  ctl c ();
  up u ();
  defparam g[1].n.l.W = 5;
  defparam c.N = 2, c.two.l.W = 9;
  initial begin
    #2 $display("n1.l.v: %0d bits, n2.l.v: %0d bits", $bits(n1.l.v), $bits(n2.l.v));
    n1.l.v = '1;
    n2.l.v = '1;
    #1 $display("n1.l.v=%0d n2.l.v=%0d", n1.l.v, n2.l.v);
  end
endmodule

// a second top-level module (23.3.1) with an absolute name
module annotate;
  defparam top.g[0].n.l.W = 3;
endmodule
