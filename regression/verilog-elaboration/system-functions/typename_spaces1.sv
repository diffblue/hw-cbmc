// White space only separates identifiers and keywords (1800-2017 20.6.1).
// The comparison is done during elaboration.
`define CHECK(expression, name) \
  if($typename(expression) == name) begin \
    assert final (1); \
  end \
  else begin \
    assert final (0); \
  end

module main;

  logic  [7:0]  v;
  logic signed [7:0] v_signed;
  logic [0:7] v_ascending;
  bit [3:0] b;
  logic [1:0] [3:0] packed_array;
  bit [7:0] unpacked_array [0:3];
  logic [7:0] unpacked_2d [0:3] [0:1];
  int dynamic_array [];
  logic scalar;
  byte unsigned bu;

  `CHECK(v, "logic[7:0]")
  `CHECK(v_signed, "logic signed[7:0]")
  `CHECK(v_ascending, "logic[0:7]")
  `CHECK(b, "bit[3:0]")
  `CHECK(packed_array, "logic[1:0][3:0]")
  `CHECK(unpacked_array, "bit[7:0]$[0:3]")
  `CHECK(unpacked_2d, "logic[7:0]$[0:3][0:1]")
  `CHECK(dynamic_array, "int$[]")
  `CHECK(scalar, "logic")
  `CHECK(bu, "byte unsigned")

endmodule
