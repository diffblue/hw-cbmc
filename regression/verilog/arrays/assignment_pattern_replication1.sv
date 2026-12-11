module main;

  // 1800-2017 10.9.1: replication in assignment patterns
  int a[1:3] = '{3{7}};
  int b[1:2][1:4] = '{2{'{2{4, 5}}}};

  typedef struct {int x, y, z;} xyz_t;
  xyz_t s = '{3{1}};

  p1: assert final (a[1] == 7 && a[2] == 7 && a[3] == 7);
  p2: assert final (b[1][1] == 4 && b[1][2] == 5 && b[2][3] == 4 && b[2][4] == 5);
  p3: assert final (s.x == 1 && s.y == 1 && s.z == 1);

endmodule
