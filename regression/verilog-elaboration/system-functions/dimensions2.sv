// The array query functions in constant expressions, and for dynamically
// sized types, 1800-2017 20.7
module main;

  logic [5:2][1:3] mixed [7:0][2:-1];
  int associative_array [int];
  int queue [$];
  int dynamic_array [];

  localparam int SIZE = $size(mixed, 3);
  localparam int DIMENSION = 4;
  logic [$size(mixed, DIMENSION) - 1:0] vector;

  p0: assert final (SIZE == 4);
  p1: assert final ($bits(vector) == 3);

  for(genvar i = 1; i <= $dimensions(mixed); i++) begin : dimension
    p2: assert final (
      $size(mixed, i) == (i == 1 ? 8 : i == 2 ? 4 : i == 3 ? 4 : 3));
  end

  wire [31:0] right = $right(mixed, 2);
  p3: assert final (right == 32'hffff_ffff);

  p4: assert final ($dimensions(mixed[7]) == 3);
  p5: assert final ($dimensions(mixed[7][0][2][1]) == 0);

  p6: assert final ($dimensions(associative_array) == 2);
  p7: assert final ($unpacked_dimensions(associative_array) == 1);
  p8: assert final ($dimensions(queue) == 2);
  p9: assert final ($unpacked_dimensions(dynamic_array) == 1);

endmodule
