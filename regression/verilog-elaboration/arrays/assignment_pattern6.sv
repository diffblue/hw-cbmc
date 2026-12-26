module main;

  // 1800-2017 10.9.1: the index keys of an array assignment pattern
  // are constant expressions, and may be combined with type keys and
  // a default key
  parameter f = 2;

  int a1[4] = '{1: 10, f: 20, default: 5};
  int a2[3] = '{int: 6, 0: 1};
  int a3[3] = '{f - 1: 3, int: 4, default: 5};

  // the key "s" is the constant 115
  bit [7:0] a4[128] = '{"s": 1, default: 0};

  initial begin
    p0: assert (a1[0] == 5 && a1[1] == 10 && a1[2] == 20 && a1[3] == 5);
    p1: assert (a2[0] == 1 && a2[1] == 6 && a2[2] == 6);
    p2: assert (a3[0] == 4 && a3[1] == 3 && a3[2] == 4);
    p3: assert (a4[115] == 1 && a4[114] == 0);
  end

endmodule
