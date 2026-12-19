// Type keys and default in assignment patterns (10.9.1, 10.9.2): they
// apply recursively to the elements of nested arrays and the members of
// nested structures; in simulation and in constant expressions.
module pattern_keys;
  typedef struct { int a; byte b; } s_t;
  typedef struct { s_t in; int n; } o_t;
  typedef struct { o_t o [2]; shortint h; } n_t;
  typedef struct packed { logic [3:0] x; logic [3:0] y; } p_t;
  typedef int i_t;
  typedef logic [3:0] nib_t;
  typedef struct { p_t p; int n; logic [1:0][3:0] m; } u_t;
  int a2 [2][3];
  int a3 [2][2][2];
  o_t o;
  s_t sa [2];
  s_t sb [2][2];
  n_t nn;
  u_t u;
  s_t s1;
  s_t ss [3];

  localparam int CA2 [2][3] = '{default: 3};
  localparam o_t CO = '{default: 6};
  localparam s_t CSA [2] = '{int: 7, default: 1};
  localparam o_t CO2 = '{int: 8, default: 1};
  localparam n_t CN = '{shortint: 5, int: 9, default: 2};
  localparam u_t CU = '{default: 1};

  initial begin
    a2 = '{default: 3};
    $display("a2: %0d %0d %0d", a2[0][0], a2[1][2], CA2[1][1]);
    a3 = '{1: '{default: 4}, default: 5};
    $display("a3: %0d %0d %0d", a3[0][1][0], a3[1][0][1], a3[1][1][1]);
    a2 = '{'{default: 1}, '{2, 3, 4}};
    $display("a2: %0d %0d", a2[0][2], a2[1][0]);
    o = '{default: 6};
    $display("o: %0d %0d %0d / %0d %0d %0d", o.in.a, o.in.b, o.n, CO.in.a, CO.in.b, CO.n);
    sa = '{int: 7, default: 1};
    $display("sa: %0d %0d %0d %0d / %0d %0d", sa[0].a, sa[0].b, sa[1].a, sa[1].b, CSA[1].a, CSA[1].b);
    o = '{int: 8, default: 1};
    $display("o: %0d %0d %0d / %0d %0d %0d", o.in.a, o.in.b, o.n, CO2.in.a, CO2.in.b, CO2.n);
    sb = '{byte: 3, default: 4};
    $display("sb: %0d %0d %0d %0d", sb[0][0].a, sb[0][1].b, sb[1][0].a, sb[1][1].b);
    // an index key and a member key take precedence; the last type key wins
    sa = '{1: '{a: 2, default: 0}, int: 5, int: 6, default: 9};
    $display("sa: %0d %0d %0d %0d", sa[0].a, sa[0].b, sa[1].a, sa[1].b);
    nn = '{shortint: 5, int: 9, default: 2};
    $display("nn: %0d %0d %0d %0d / %0d %0d %0d", nn.o[1].in.a, nn.o[0].in.b, nn.o[1].n, nn.h,
             CN.o[1].in.a, CN.o[0].in.b, CN.h);
    // a member of the type of the default value is set as a whole
    s1 = '{a: 11, b: 12};
    o = '{default: s1};
    $display("o: %0d %0d", o.in.a, o.in.b);
    ss = '{1: '{default: 7}, default: s1};
    $display("ss: %0d %0d %0d", ss[2].a, ss[0].b, ss[1].a);
    // a packed structure and a packed array with two dimensions are not
    // simple bit vector types (6.11.1): the default sets their members and
    // elements
    u = '{default: 1};
    $display("u: %h %0d %h / %h %h", u.p, u.n, u.m, CU.p, CU.m);
    u = '{int: 3, default: 2};
    $display("u: %h %0d %h", u.p, u.n, u.m);
    // type names as keys (A.6.7.1): an alias of int matches the int
    // members of nested structures; a structure type key sets the members
    // of that type as a whole; the last type key wins
    sa = '{i_t: 5, default: 1};
    $display("named: %0d %0d %0d %0d", sa[0].a, sa[0].b, sa[1].a, sa[1].b);
    o = '{s_t: s1, default: 0};
    $display("named: %0d %0d %0d", o.in.a, o.in.b, o.n);
    ss = '{s_t: s1};
    $display("named: %0d %0d", ss[2].a, ss[0].b);
    nn = '{o_t: '{default: 3}, default: 4};
    $display("named: %0d %0d %0d", nn.o[1].in.a, nn.o[0].n, nn.h);
    sa = '{int: 1, i_t: 2, default: 0};
    $display("named: %0d %0d", sa[0].a, sa[1].a);
    u = '{nib_t: 4'ha, default: 2};
    $display("named: %h %0d %h", u.p, u.n, u.m);
  end
endmodule
