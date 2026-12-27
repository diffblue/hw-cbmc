// The conditional operator (11.4.11): an ambiguous 4-state condition
// combines the branches bit by bit with x bits, so a 4-state condition
// makes a result of 2-state branches 4-state; a 2-state condition keeps
// it 2-state, and branches of one enum type keep the enum type.
module cond_states;
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  typedef enum bit [1:0] {A, B} e_t;
  bit [3:0] a, b;
  bit signed [3:0] s, t;
  logic l;
  bit k;
  e_t e;
  `CHECK(c1, type(l ? a : b) == type(logic [3:0]))
  `CHECK(c2, type(k ? a : b) == type(bit [3:0]))
  `CHECK(c3, type(l ? s : t) == type(logic signed [3:0]))
  `CHECK(c4, type(l ? A : B) == type(e_t))
  initial e = l ? A : B;
endmodule
