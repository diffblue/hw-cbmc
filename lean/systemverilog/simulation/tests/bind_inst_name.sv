// `bind name instantiation;` where `name` is both the name of a module
// and of an instance: the instance is bound into the instance only
// (23.11).  The simple name is resolved as an instance name like the
// first name of a hierarchical name (23.8 a to c): in the scope of the
// directive and its enclosing scopes up to the module, then upwards in
// the parents of the instance.  The name of a module that only matches
// the module of an enclosing instance, or a generate block, is no instance
// name: then the directive binds into all instances of the module.
//   top.m is an instance of `other`; the instance u of the module `m` gets
//   no instance (bind m ... in top and, upwards from top.s, in sub)
//   top.g is a generate block, so `bind g ...` binds into all instances of
//   the module g: top.g.x and top.gy
//   in top.n1.gi.i, `nest` matches the module of the enclosing instance
//   top.n1 only: all instances of nest, top.n1 and top.n2
module probe (input logic [7:0] v);
  initial #1 $display("%m: v=%0d", v);
endmodule
module m (input logic [7:0] v); endmodule
module other (input logic [7:0] v); endmodule
module g (input logic [7:0] v); endmodule
module sub;
  bind m probe p_up (v);
endmodule
module inner;
  bind nest probe p_nest (v);
endmodule
module nest #(parameter bit P = 0) (input logic [7:0] v);
  if (P) begin : gi
    inner i ();
  end
endmodule
module top;
  logic [7:0] x = 1, y = 2, z = 3, w = 4;
  m u (x);
  other m (y);
  sub s ();
  bind m probe p (v);
  if (1) begin : g
    g x (z);
  end
  g gy (w);
  bind g probe p_g (v);
  nest #(1) n1 (x);
  nest n2 (y);
endmodule
