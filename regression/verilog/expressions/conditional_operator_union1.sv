// The conditional operator on unpacked unions, used where a vector is
// expected. The operands are combined as unions (1800-2017 11.4.11), and
// the result then decays to a vector, as an operand that is an unpacked
// union does otherwise.
module main(input c, input [7:0] v);

  typedef union { bit [7:0] a; bit [3:0] b; } u_t;
  u_t u1, u2, u3;
  assign u1.a = 2, u2.a = 2, u3.a = 6;

  bit [7:0] arr [0:7];

  // a condition: bit 0 of the union is 0
  bit q_if;
  always_comb if(c ? u1 : u2) q_if = 1; else q_if = 0;
  p0: assert final (q_if == 1);
  n0: assert final (q_if == 0);

  // logical operators
  p1: assert final (!(c ? u1 : u2) == 0);
  p2: assert final (((c ? u1 : u2) && 1'b1) == 1);

  // the condition of another conditional operator
  p3: assert final (((c ? u1 : u2) ? 8'd10 : 8'd20) == 10);

  // the index of a bit-select and of an array
  p4: assert final (v[c ? u1 : u2] == v[2]);
  p5: assert final (arr[c ? u1 : u2] == arr[2]);

  // a case expression
  bit q_case;
  always_comb case(c ? u1 : u2) 2: q_case = 1; default: q_case = 0; endcase
  p6: assert final (q_case == 1);

  // casts
  wire [15:0] w = 16'(c ? u1 : u2);
  wire signed [7:0] s = $signed(c ? u1 : u2);
  p7: assert final (w == 2);
  p8: assert final (s == 2);

  // a property
  p9: assert final (c ? u1 : u2);

  // A nested conditional operator is combined as a union, too: the
  // operands differ, hence the result is the value given by Table 7-1,
  // and not 2, which is what combining 2 and 6 bit by bit gives.
  u_t y, z;
  assign y = 1'bx ? (c ? u1 : u2) : u3;
  assign z = 1'bx ? u3 : (c ? u1 : u2);
  p10: assert final (y.a == 0);
  p11: assert final (z.a == 0);

  // A nested conditional operator with a known condition
  u_t k;
  assign k = c ? (c ? u1 : u3) : u3;
  p12: assert final (k.a == (c ? 2 : 6));

endmodule
