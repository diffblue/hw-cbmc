module main;

  logic [7:0] v;
  logic signed [7:0] signed_v;
  reg [7:0] r;
  wire [7:0] w;
  integer i;
  logic [3:0][7:0] packed_array;
  logic [7:0] unpacked_array [4];

  bit [7:0] b;
  int n;

  // Bit-selects and part-selects of four-valued vectors are four-valued.
  // They are unsigned (1800-2017 11.8.1).
  initial assert($typename(v[0])=="logic");
  initial assert($typename(v[i])=="logic");
  initial assert($typename(v[3:0])=="logic[3:0]");
  initial assert($typename(v[i+:4])=="logic[3:0]");
  initial assert($typename(v[i-:4])=="logic[3:0]");
  initial assert($typename(signed_v[3])=="logic");
  initial assert($typename(signed_v[7:0])=="logic[7:0]");
  initial assert($typename(r[0])=="logic");
  initial assert($typename(w[5:4])=="logic[1:0]");
  initial assert($typename(i[0])=="logic");
  initial assert($typename(i[7:0])=="logic[7:0]");
  initial assert($typename(packed_array[1][0])=="logic");
  initial assert($typename(packed_array[1][3:0])=="logic[3:0]");
  initial assert($typename(unpacked_array[1][0])=="logic");
  initial assert($typename(unpacked_array[1][3:0])=="logic[3:0]");
  initial assert($typename(v[8])=="logic");

  // those of two-valued vectors are two-valued
  initial assert($typename(b[0])=="bit");
  initial assert($typename(b[n])=="bit");
  initial assert($typename(b[3:0])=="bit[3:0]");
  initial assert($typename(b[n+:4])=="bit[3:0]");
  initial assert($typename(b[n-:4])=="bit[3:0]");
  initial assert($typename(n[0])=="bit");
  initial assert($typename(n[7:0])=="bit[7:0]");
  initial assert($typename(b[8])=="bit");

endmodule
