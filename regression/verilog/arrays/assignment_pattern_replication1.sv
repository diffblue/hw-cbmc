module main;

  // 1800-2017 10.9.1: replication in assignment patterns
  int a[1:3] = '{3{7}};
  int b[1:2][1:4] = '{2{'{2{4, 5}}}};

  typedef struct {int x, y, z;} xyz_t;
  xyz_t s = '{3{1}};

  // the same with an assignment pattern expression type
  typedef int array_t[1:3];
  typedef int array2_t[1:2][1:4];
  localparam N = 3;
  array_t c = array_t'{N{8}};
  array2_t d = array2_t'{2{'{2{6, 9}}}};
  xyz_t t = xyz_t'{3{2}};

  p1: assert final (a[1] == 7 && a[2] == 7 && a[3] == 7);
  p2: assert final (b[1][1] == 4 && b[1][2] == 5 && b[2][3] == 4 && b[2][4] == 5);
  p3: assert final (s.x == 1 && s.y == 1 && s.z == 1);
  p4: assert final (c[1] == 8 && c[2] == 8 && c[3] == 8);
  p5: assert final (d[1][1] == 6 && d[1][2] == 9 && d[2][3] == 6 && d[2][4] == 9);
  p6: assert final (t.x == 2 && t.y == 2 && t.z == 2);

endmodule
