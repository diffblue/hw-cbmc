// The conditional operator with an ambiguous (x) condition on unpacked
// aggregates and reals (1800-2017 11.4.11): the result is either operand
// if they are equal.  Otherwise, unpacked arrays are combined element by
// element, and an element that differs is the default value of its type
// (Table 7-1); the result for the other types is the default value.
module main;

  typedef struct { int a; int b; } s_t;
  typedef union { int i; bit [31:0] w; } u_t;
  typedef int a_t [0:1];
  typedef s_t sa_t [0:1];
  typedef int m_t [0:1][0:1];
  typedef logic [3:0] l_t [0:1];

  s_t s1 = '{1, 3}, s2 = '{2, 3}, s;
  u_t u1, u2, u;
  a_t a1 = '{1, 2}, a2 = '{1, 4}, a;
  sa_t sa1 = '{'{1, 1}, '{2, 2}}, sa2 = '{'{1, 1}, '{3, 2}}, sa;
  m_t m1 = '{'{1, 2}, '{3, 4}}, m2 = '{'{1, 2}, '{3, 5}}, m;
  l_t l1 = '{4'd1, 4'd2}, l2 = '{4'd1, 4'd3}, l;
  real r;
  logic c = 1'bx;

  // the same in constant expressions
  localparam s_t ps1 = '{1, 3}, ps2 = '{2, 3};
  localparam a_t pa1 = '{1, 2}, pa2 = '{1, 4};
  localparam s_t ps = 1'bx ? ps1 : ps2;
  localparam s_t pe = 1'bx ? ps1 : ps1;
  localparam a_t pa = 1'bx ? pa1 : pa2;

  initial begin
    u1.i = 1;
    u2.i = 3;

    s = c ? s1 : s2;
    $display("struct: %0d %0d", s.a, s.b);
    s = c ? s1 : s1;
    $display("equal structs: %0d %0d", s.a, s.b);
    u = c ? u1 : u2;
    $display("union: %0d", u.i);
    a = c ? a1 : a2;
    $display("array: %0d %0d", a[0], a[1]);
    sa = c ? sa1 : sa2;
    $display("array of structs: %0d %0d %0d %0d",
             sa[0].a, sa[0].b, sa[1].a, sa[1].b);
    // the elements of m are arrays
    m = c ? m1 : m2;
    $display("2D array: %0d %0d %0d %0d", m[0][0], m[0][1], m[1][0], m[1][1]);
    // an element is not combined bit by bit
    l = c ? l1 : l2;
    $display("4-state array: %b %b", l[0], l[1]);
    r = c ? 1.5 : 2.5;
    $display("real: %0.1f", r);

    // conditions that are not ambiguous
    s = 2'b1x ? s1 : s2;
    $display("true: %0d %0d", s.a, s.b);
    s = 2'b00 ? s1 : s2;
    $display("false: %0d %0d", s.a, s.b);

    $display("constant struct: %0d %0d", ps.a, ps.b);
    $display("constant equal structs: %0d %0d", pe.a, pe.b);
    $display("constant array: %0d %0d", pa[0], pa[1]);
  end

endmodule
