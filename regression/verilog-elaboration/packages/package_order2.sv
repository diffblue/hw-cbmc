// Types of a package that comes later in the compilation unit, used through
// a wildcard import: the parser does not know the names yet, and must get to
// the error for the order of compilation (26.3).
module user import q2::*; (input pair_t i, output byte_t o);
  pair_t r;
  pair_t a, b;
  pair_t c = '{a: 1, b: 2};
  pair_t arr [2];
  byte_t [1:0] w;
  function automatic byte_t f(pair_t p, byte_t k);
    pair_t t;
    t = p;
    return t.a ^ k;
  endfunction
  always_comb begin
    pair_t t2;
    t2 = i;
    r = t2;
    a = r; b = a; arr[0] = b; arr[1] = c;
    w = {i.a, i.b};
  end
  assign o = f(r, w[0]);
endmodule
package q2;
  typedef logic [7:0] byte_t;
  typedef struct packed { byte_t a; byte_t b; } pair_t;
endpackage
