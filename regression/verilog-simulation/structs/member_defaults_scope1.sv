// Default member values do not affect the type rules (1800-2017 6.22): two
// variables of the same type can be assigned and compared, and passed to
// ports, subroutines and type parameters.
typedef struct { int a = 3; int b; } t;

module child(input t i, output t o);
  assign o = i;
endmodule

module gen #(type T = int);
  T v;
endmodule

module main;
  struct { int a = 1; int b; } x, y;
  t u, v, w;
  t vars[2];

  gen #(t) g();
  child c(u, w);

  function automatic int sum(t s);
    return s.a + s.b;
  endfunction

  initial begin
    x.a = 5;
    y = x;
    $display("%0d %b", y.a, x == y);
    u.b = 4;
    v = u;
    vars[1] = v;
    $display("%b %b %0d", u == v, vars[1] == u, sum(vars[1]));
    #1 $display("%p %p", w, g.v);
    $display("%b", type(u) == type(w));
  end
endmodule
