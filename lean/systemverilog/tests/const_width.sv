// Constant expressions are evaluated with the bit lengths and signedness
// of 11.6 and 11.8.2, as at run time (11.2.1).  Each `chk` array has size
// 1 if its condition holds, and an illegal size -1 otherwise.
module const_width;
  `define CHECK(n, c) bit n [(c) ? 1 : -1];
  // context-determined operators at the width of the expression
  `CHECK(c1, 4'd15 + 4'd1 == 4'd0)
  `CHECK(c2, ~4'h0 == 4'hF)
  `CHECK(c3, -4'd1 == 4'd15)
  `CHECK(c4, (4'hF << 1) == 4'hE)
  `CHECK(c5, 4'd3 - 4'd5 > 4'd0)
  `CHECK(c6, 8'hFF * 8'h2 == 8'hFE)
  // a 32-bit operand widens the context
  `CHECK(c7, 4'hF + 1 == 5'd16)
  `CHECK(c8, 4'hF + 4'h1 == 16)
  // the self-determined operand of a shift, and of a concatenation
  `CHECK(c9, {4'hF + 4'h1} == 4'h0)
  `CHECK(c10, (1 << 4'hF) == 32'h8000)
  // signedness: an unsigned operand makes the comparison unsigned
  `CHECK(c11, -1 > 0 == 0)
  `CHECK(c12, (-1 > 1'b0) == 1)
  `CHECK(c13, 4'sb1000 < 4'sb0111)
  `CHECK(c14, $signed(4'b1000) == -8)
  `CHECK(c15, $unsigned(-4'sd1) == 15)
  // sign extension of signed operands, zero extension of unsigned ones
  `CHECK(c16, 4'sb1111 == 8'sb11111111)
  `CHECK(c17, 4'b1111 != 8'sb11111111)
  // the 32-bit integer context of unsized constants
  `CHECK(c18, 2 ** 32 == 0)
  `CHECK(c19, 32'hFFFF_FFFF + 1 == 0)
  `CHECK(c20, 64'hFFFF_FFFF + 1 == 64'h1_0000_0000)
  // arithmetic shift of a signed value
  `CHECK(c21, (4'sb1000 >>> 1) == 4'sb1100)
  `CHECK(c22, (4'b1000 >>> 1) == 4'b0100)
  // division truncates toward zero; unsigned division of a negative
  // number at 32 bits
  `CHECK(c23, -7 / 2 == -3)
  `CHECK(c24, -7 % 2 == -1)
  `CHECK(c25, 32'hFFFF_FFF9 / 2 == 32'h7FFF_FFFC)
  // reduction and logical operators
  `CHECK(c26, &4'hF && !(|4'h0) && ^4'b0111)
  // case equality with x and z, and unknown results
  `CHECK(c27, 4'b10x1 === 4'b10x1)
  `CHECK(c28, 4'b10z1 !== 4'b10x1)
  `CHECK(c29, (4'b10x1 == 4'b10x1) !== 1'b1)
  `CHECK(c30, 4'b1001 ==? 4'b1xx1)
  `CHECK(c31, ((1'bx ? 4'b1100 : 4'b1010) === 4'b1xx0))
  // division by zero yields x (11.4.2)
  `CHECK(c32, (8'd4 / 8'd0) === 8'hxx)
  // conditional operator: the context reaches both branches
  `CHECK(c33, (1 ? 4'hF + 4'h1 : 5'd0) == 5'd16)
  // unbased unsized literals fill the context
  `CHECK(c34, '1 == 8'hFF && ('1 + 8'h0) == 8'hFF)
  // replication and concatenation
  `CHECK(c35, {2{2'b10}} == 4'b1010 && {4'h1, 4'h2} == 8'h12)
  // inside (11.4.13)
  `CHECK(c36, (4'd5 inside {[4'd1:4'd6], 4'd9}) && !(4'd7 inside {[1:6]}))
  // casts (6.24)
  `CHECK(c37, 4'(8'hAB) == 4'hB && signed'(4'hF) == -1 && int'(3.6) == 4)
  // part-selects and bit-selects of a constant
  localparam logic [7:0] P = 8'hA5;
  `CHECK(c38, P[7:4] == 4'hA && P[0] == 1'b1 && P[1 +: 2] == 2'b10 && P[7 -: 3] == 3'b101)
  `CHECK(c39, P[8] === 1'bx)
  // a parameter keeps the value converted to its type
  localparam logic [3:0] Q = 8'hFF;
  localparam int unsigned U = -1;
  localparam R = 4'd15 + 4'd1;
  localparam S = 4'd15 + 1;
  `CHECK(c40, Q == 4'hF && U == 32'hFFFF_FFFF && R == 0 && S == 16)
  `CHECK(c41, $bits(R) == 4 && $bits(S) == 32)
  // the width of a declaration
  logic [((4'd15 + 4'd1 == 4'd0) ? 3 : 0):0] v;
  `CHECK(c42, $bits(v) == 4)
  // enum values are assigned to the base type (6.19)
  typedef enum logic [3:0] { T = 4'h6, F = 4'h9 } mubi_t;
  `CHECK(c43, T == ~F)
  typedef enum logic [1:0] { E0 = 2'd3 + 2'd1, E1 } e_t;
  `CHECK(c44, E0 == 0 && E1 == 1)
  // 4-state parameter values
  localparam logic [3:0] X = 4'b1x0z;
  `CHECK(c45, X === 4'b1x0z && X[3] == 1'b1)
  // strings
  localparam string Str = "abc";
  `CHECK(c46, Str == "abc" && $bits("ab") == 16)
  // the OpenTitan idiom: a static assertion in a function
  function automatic bit f();
    bit unused [((T == ~F) ? 1 : -1)];
    unused = '{default: 1'b0};
    return unused[0];
  endfunction
endmodule
