package pkg;
  typedef enum logic [2:0] { A = 1, B = 2, C = 3 } pkg_enum;
endpackage

typedef enum int { MINUS = -1, ZERO = 0 } unit_enum;

module sub(input clk, input pkg::pkg_enum in, output pkg::pkg_enum out);
  typedef enum logic [1:0] { SA, SB } sub_enum;
  sub_enum s = SA;
  always @(posedge clk) s <= SB;
  assign out = in;
endmodule

module main(input clk);

  typedef struct packed {
    logic [3:0] a;
    pkg::pkg_enum e;
    bit b;
  } struct_type;

  typedef union packed {
    logic [7:0] w;
    struct packed { logic [3:0] h, l; } n;
  } union_type;

  struct_type st = 0;
  union_type un = 8'h53;
  unit_enum minus = MINUS;
  unit_enum no_member = unit_enum'(-5);
  pkg::pkg_enum from_pkg = pkg::B, port;
  byte signed_byte = -3;
  logic [0:1][3:0] ascending = 8'h12;
  bit [0:0] vector = 1;
  real r = 1.5;
  event e = null;

  if(1) begin : g
    enum { GA, GB } in_block = GB;
  end

  sub instance1(clk, from_pkg, port);

  bit second = 0;

  always @(posedge clk) begin
    second <= 1;
    st <= '{a: 3, e: pkg::C, b: 1};
  end

  // expected to fail
  p0: assert property (@(posedge clk) !second);

endmodule
