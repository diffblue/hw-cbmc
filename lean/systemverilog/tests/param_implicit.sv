// A parameter without a type and range has the type and range of its
// final value (6.20.2): an integral value gives a logic vector of its size
// and signedness (also for a value of an enum, structure, string literal
// or 2-state type), and an unsized value such as '0 at least 32 bits.
module param_implicit;
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  typedef enum logic [2:0] {A, B} e_t;
  typedef struct packed { logic [3:0] x; bit [1:0] y; } s_t;
  localparam s_t S = '{4'd1, 2'd2};
  localparam int unsigned U = 7;
  parameter P1 = A;
  parameter P2 = S;
  parameter P3 = "abc";
  parameter P4 = $countones(5);
  parameter P5 = '0;
  parameter P6 = 'x;
  parameter P7 = U;
  parameter signed P8 = 4'b1111;
  parameter P9 = 1.5;
  parameter P10 = 1'b1;
  `CHECK(c1, type(P1) == type(logic [2:0]))
  `CHECK(c2, type(P2) == type(logic [5:0]))
  `CHECK(c3, type(P3) == type(logic [23:0]))
  `CHECK(c4, type(P4) == type(logic signed [31:0]))
  `CHECK(c5, type(P5) == type(logic [31:0]))
  `CHECK(c6, $isunknown(P6) && $bits(P6) == 32)
  `CHECK(c7, type(P7) == type(logic [31:0]))
  `CHECK(c8, type(P8) == type(logic signed [3:0]) && P8 == -1)
  `CHECK(c9, type(P9) == type(real))
  `CHECK(c10, type(P10) == type(logic [0:0]) && P10[0] == 1)
  `CHECK(c11, P2 == 6'b000110 && P3 == 24'h616263)
endmodule
