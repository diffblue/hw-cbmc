// The comparison is done during elaboration.
`define CHECK(select, name) \
  if($typename(select) == name) begin \
    assert final (1); \
  end \
  else begin \
    assert final (0); \
  end

module main;

  logic [7:0] v;
  logic signed [7:0] signed_v;
  reg [7:0] r;
  wire [7:0] w;
  logic [0:7] ascending_v;
  integer i;
  logic [3:0][7:0] packed_array;
  logic [7:0] unpacked_array [4];
  struct packed { logic [3:0] x; bit [3:0] y; } s;
  union packed { logic [7:0] x; bit [7:0] y; } u;
  enum logic [3:0] { A, B } e;

  bit [7:0] b;
  bit [0:7] ascending_b;
  int n;
  struct packed { bit [3:0] x, y; } s_two_valued;

  // Bit-selects and part-selects of four-valued vectors are four-valued.
  // They are unsigned (1800-2017 11.8.1).
  `CHECK(v[0], "logic")
  `CHECK(v[i], "logic")
  `CHECK(v[3:0], "logic[3:0]")
  `CHECK(v[i+:4], "logic[3:0]")
  `CHECK(v[i-:4], "logic[3:0]")
  `CHECK(signed_v[3], "logic")
  `CHECK(signed_v[7:0], "logic[7:0]")
  `CHECK(r[0], "logic")
  `CHECK(w[5:4], "logic[1:0]")
  `CHECK(ascending_v[0], "logic")
  `CHECK(ascending_v[0:3], "logic[3:0]")
  `CHECK(ascending_v[i+:4], "logic[3:0]")
  `CHECK(i[0], "logic")
  `CHECK(i[7:0], "logic[7:0]")
  `CHECK(packed_array[1][0], "logic")
  `CHECK(packed_array[1][3:0], "logic[3:0]")
  `CHECK(unpacked_array[1][0], "logic")
  `CHECK(unpacked_array[1][3:0], "logic[3:0]")
  `CHECK(s[7], "logic")
  `CHECK(s[0], "logic")
  `CHECK(s[i], "logic")
  `CHECK(s[3:0], "logic[3:0]")
  `CHECK(s[i+:4], "logic[3:0]")
  `CHECK(s.x[1:0], "logic[1:0]")
  `CHECK(s.y[1:0], "bit[1:0]")
  `CHECK(u[0], "logic")
  `CHECK(u[3:0], "logic[3:0]")
  `CHECK(e[0], "logic")
  `CHECK(v[8], "logic")

  // those of two-valued vectors are two-valued
  `CHECK(b[0], "bit")
  `CHECK(b[n], "bit")
  `CHECK(b[3:0], "bit[3:0]")
  `CHECK(b[n+:4], "bit[3:0]")
  `CHECK(b[n-:4], "bit[3:0]")
  `CHECK(ascending_b[0], "bit")
  `CHECK(ascending_b[0:3], "bit[3:0]")
  `CHECK(n[0], "bit")
  `CHECK(n[7:0], "bit[7:0]")
  `CHECK(s_two_valued[0], "bit")
  `CHECK(s_two_valued[3:0], "bit[3:0]")
  `CHECK(b[8], "bit")

endmodule
