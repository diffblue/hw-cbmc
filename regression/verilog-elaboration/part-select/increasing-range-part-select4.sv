module main;

  // An increasing range of packed elements, each with an increasing range
  wire [0:3][0:7] a = 32'h01020304;

  // A decreasing range
  wire [3:0][7:0] b = 32'h01020304;

  // Members with an increasing and with a decreasing range
  struct packed { logic [0:7] f; logic [7:0] g; } s;
  assign s = 16'hA5C3;

  // An increasing range, assigned using part-selects
  logic [0:7] v;
  assign v[0:3] = 4'h1;
  assign v[4:7] = 4'h2;

  p0: assert final (a[0:1] == 16'h0102);
  p1: assert final (a[1][4:7] == 4'h2);
  p2: assert final (b[3:2] == 16'h0102);
  p3: assert final (b[2][3:0] == 4'h2);
  p4: assert final (s.f[0:3] == 4'hA);
  p5: assert final (s.g[7:4] == 4'hC);
  p6: assert final ({v[0:3], v[4:7]} == 8'h12);

endmodule
