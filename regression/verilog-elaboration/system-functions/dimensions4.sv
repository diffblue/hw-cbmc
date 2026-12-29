module main;

  logic [3:0] array [7:0];

  // $dimensions does not have a dimension argument
  assert final ($dimensions(array, 1) == 2);

endmodule
