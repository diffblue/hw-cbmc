module main(input [7:0] a, input c);

  // 1800-2017 11.4.11: the conditional operator with an ambiguous (x/z)
  // condition on unpacked operands whose lowering must not be repeated,
  // e.g., shifts or a nested conditional operator
  typedef bit [7:0] t [0:1];
  t arr, y1;
  assign y1 = 2'b1x ? t'{a << 1, a >> 1} : arr;
  p0: assert final (y1[0] == {a[6:0], 1'b0});

  typedef int i_t [0:0];
  i_t x0 = '{5}, x1 = '{5}, x2 = '{7}, y2;
  assign y2 = 2'b1x ? x0 : ((c ? 1'b1 : 1'bx) ? x1 : x2);
  p1: assert final (y2[0] == 5);

  // The value given by Table 7-1 for an enum is that of its base type.
  typedef enum bit [3:0] { A, B, C } e_t;
  typedef struct { e_t e; int i; } s_t;
  s_t s1 = '{e: B, i: 7}, s2 = '{e: C, i: 8}, y3;
  e_t ea1 [0:1] = '{A, B}, ea2 [0:1] = '{A, C}, y4 [0:1];
  assign y3 = 1'bx ? s1 : s2;
  assign y4 = 1'bx ? ea1 : ea2;
  p2: assert final (y3.e == A && y3.i == 0);
  p3: assert final (y4[0] == A && y4[1] == A);

  // fails: the structs differ, so the result is not the first operand
  n0: assert final (y3.i == 7);

endmodule
