// Named types with packed dimensions (A.2.1.1 data_type_or_implicit,
// A.2.2.1 data_type), and package-scoped types of packages that come later
// in the compilation unit.
module user #(parameter q::pair_t [1:0] P = q::Pairs,
              parameter q::pair_t Q = '{a: 5, b: 6},
              localparam q::byte_t [1:0] R = 16'h1234)
  (input q::pair_t [1:0] i, input q::pair_t j, output q::byte_t [3:0] o);
  typedef q::pair_t [2:0] triple_t;
  localparam q::pair_t [1:0] L = P;
  localparam triple_t T = {P, Q};
  parameter int W [1:0] = '{1, 2};
  q::pair_t [1:0] v;
  triple_t t;
  struct packed { q::pair_t [1:0] m; logic x; } s;
  function q::pair_t [1:0] swap(input q::pair_t [1:0] x);
    return {x[0], x[1]};
  endfunction
  function automatic q::byte_t g(q::pair_t p);
    q::byte_t [1:0] tmp;
    tmp = p;
    return tmp[0];
  endfunction
  initial begin
    q::pair_t [1:0] w;
    w = swap(i);
    v = w;
  end
  assign o = {L, R};
  assign s = {i, 1'b0};
  assign t = T;
endmodule
package q;
  typedef logic [7:0] byte_t;
  typedef struct packed { byte_t a; byte_t b; } pair_t;
  localparam pair_t [1:0] Pairs = '{'{a: 1, b: 2}, '{a: 3, b: 4}};
  parameter pair_t [1:0] Pairs2 = Pairs;
endpackage
