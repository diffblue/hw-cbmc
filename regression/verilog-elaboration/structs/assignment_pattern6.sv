module main;

  typedef struct { int x; int y; } st;
  typedef struct { bit [7:0] a; st s; int arr[2]; } nested;

  // 1800-2017 10.9.2: member keys, type keys and a default key
  st s1 = '{x: 1, default: 7};
  st s2 = '{int: 4};
  st s3 = '{y: 2, int: 4, default: 5};

  // the default applies to the members of nested structures and to the
  // elements of nested unpacked arrays
  nested n = '{a: 1, default: 9};

  initial begin
    p0: assert (s1.x == 1 && s1.y == 7);
    p1: assert (s2.x == 4 && s2.y == 4);
    p2: assert (s3.x == 4 && s3.y == 2);
    p3: assert (n.a == 1 && n.s.x == 9 && n.s.y == 9 && n.arr[0] == 9 && n.arr[1] == 9);
  end

endmodule
