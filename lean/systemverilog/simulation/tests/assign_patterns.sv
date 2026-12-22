// Assignment patterns at run time (10.9): positional, index keys, default,
// type keys (an index key wins over a type key, which wins over default,
// 10.9.1), replication, nested patterns of a two-dimensional array, queues
// and dynamic arrays, member and type keys of unpacked structures (10.9.2),
// a nested structure, packed structures and arrays of them, a vector and a
// packed array, string literals to bytes, non-constant items.
module tb;
  typedef struct { int a; byte b; logic [3:0] c; } s_t;
  typedef struct { s_t in; int n; } o_t;
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } p_t;
  int a1 [4];
  int a2 [2][3];
  int a3 [1:4];
  int q [$];
  int d [];
  s_t s;
  o_t o;
  p_t p;
  p_t pa [2];
  logic [7:0] v;
  logic [1:0][3:0] pk;
  byte by [3];
  int i;
  initial begin
    a1 = '{1, 2, 3, 4};
    $display("%0d %0d %0d %0d", a1[0], a1[1], a1[2], a1[3]);
    a1 = '{default: 7, 2: 9};
    $display("%0d %0d %0d %0d", a1[0], a1[1], a1[2], a1[3]);
    a1 = '{int: 5, 1: 6};
    $display("%0d %0d %0d %0d", a1[0], a1[1], a1[2], a1[3]);
    a1 = '{2{8, 9}};
    $display("%0d %0d %0d %0d", a1[0], a1[1], a1[2], a1[3]);
    a3 = '{1: 10, 4: 40, default: -1};
    $display("%0d %0d %0d %0d", a3[1], a3[2], a3[3], a3[4]);
    a2 = '{'{1, 2, 3}, '{4, 5, 6}};
    $display("%0d %0d %0d %0d", a2[0][0], a2[0][2], a2[1][0], a2[1][2]);
    a2 = '{1: '{default: 4}, 0: '{3{8}}};
    $display("%0d %0d %0d %0d", a2[0][0], a2[0][2], a2[1][0], a2[1][2]);
    q = '{3, 4, 5};
    $display("%0d %0d", q.size(), q[2]);
    q = '{2{1, 2}};
    $display("%0d %0d", q.size(), q[3]);
    q = '{q[1], 7};
    $display("%0d %0d", q.size(), q[3]);
    d = '{9, 8};
    $display("%0d %0d", d.size(), d[1]);
    s = '{1, 8'd2, 4'h3};
    $display("%0d %0d %0d", s.a, s.b, s.c);
    s = '{c: 4'hf, default: 0};
    $display("%0d %0d %0d", s.a, s.b, s.c);
    s = '{int: 11, byte: 12, default: 1};
    $display("%0d %0d %0d", s.a, s.b, s.c);
    s = '{b: 5, int: 6, default: 2};
    $display("%0d %0d %0d", s.a, s.b, s.c);
    o = '{in: '{a: 1, b: 2, c: 3}, n: 4};
    $display("%0d %0d %0d %0d", o.in.a, o.in.b, o.in.c, o.n);
    p = '{4'h5, 4'ha};
    $display("%h", p);
    p = '{lo: 4'h1, hi: 4'h2};
    $display("%h", p);
    p = '{default: 4'h7};
    $display("%h", p);
    pa = '{'{4'h1, 4'h2}, '{hi: 4'h3, lo: 4'h4}};
    $display("%h %h", pa[0], pa[1]);
    v = '{1, 0, 1, 0, 0, 0, 0, 1};
    $display("%b", v);
    v = '{7: 1, 0: 1, default: 0};
    $display("%b", v);
    v = '{default: 1};
    $display("%b", v);
    pk = '{4'h9, 4'h6};
    $display("%h", pk);
    pk = '{0: 4'hc, default: 4'h3};
    $display("%h", pk);
    by = '{"a", "b", "c"};
    $display("%s%s%s", by[0], by[1], by[2]);
    i = 2;
    a1 = '{i, i + 1, i * 2, i - 3};
    $display("%0d %0d %0d %0d", a1[0], a1[1], a1[2], a1[3]);
  end
endmodule
