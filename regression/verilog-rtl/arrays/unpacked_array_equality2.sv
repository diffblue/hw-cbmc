module main(input [7:0] a, input [7:0] b, input c);

  // 1800-2017 7.2.2, 7.4.3: equality of unpacked structures, of
  // multi-dimensional unpacked arrays, and of arrays of structures
  typedef struct { bit [7:0] x; bit [3:0] y [0:1]; } s_t;
  typedef bit [7:0] m_t [0:1][1:0];
  typedef s_t as_t [0:1];

  s_t s1, s2;
  assign s1 = '{a, '{1, b[3:0]}};
  assign s2 = '{b, '{1, a[3:0]}};
  p0: assert final ((s1 == s2) == (a == b));
  p1: assert final ((s1 != s2) == (a != b));

  m_t m1, m2;
  assign m1 = '{'{2, a}, '{b, 3}};
  assign m2 = '{'{2, b}, '{b, 3}};
  p2: assert final ((m1 == m2) == (a == b));

  as_t t1, t2;
  assign t1 = '{s1, s2};
  assign t2 = '{s1, c ? s2 : s1};
  p3: assert final ((t1 == t2) == (c || a == b));

  // in a continuous assignment and in a procedure
  wire e = m1 == m2;
  bit q;
  always_comb if(s1 == s2) q = 1; else q = 0;
  p4: assert final (e == (a == b));
  p5: assert final (q == (a == b));

  // fails: only one of the elements is equal
  n0: assert final (m1 == m2);

endmodule
