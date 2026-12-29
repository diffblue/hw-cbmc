module main;

  // Parameters whose type is a packed array of a named packed type
  // (1800-2017 7.4.1): a packed struct, a packed union, a vector and
  // a packed array.
  typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;
  typedef union packed { logic [7:0] w; s_t s; } u_t;
  typedef logic [3:0] nibble_t;
  typedef logic [1:0][3:0] byte_t;

  localparam s_t [1:0] S = 16'h1234;
  localparam u_t [1:0] U = 16'h1234;
  localparam nibble_t [1:0] N = 8'h12;
  localparam byte_t T = 8'h12;
  localparam byte_t [0:1] T2 = 16'h1234;

  p1: assert final (S == 16'h1234 && S[1] == 8'h12 && S[0] == 8'h34);
  p2: assert final (S[1].a == 4'h1 && S[1].b == 4'h2 && S[0].a == 4'h3);
  p3: assert final (S[0].b[2] == 1'b1 && S[0].b[3] == 1'b0);
  p4: assert final (U == 16'h1234 && U[1].w == 8'h12 && U[0].s.b == 4'h4);
  p5: assert final (N == 8'h12 && N[1] == 4'h1 && N[0] == 4'h2);
  p6: assert final (T == 8'h12 && T[1] == 4'h1 && T[0] == 4'h2);
  p7: assert final (T2 == 16'h1234 && T2[0] == 8'h12 && T2[1][1] == 4'h3);
  p8: assert final (T2[1][0][2] == 1'b1 && $bits(T2) == 16);
  p9: assert final (S[1].b == 4'h1);

endmodule
