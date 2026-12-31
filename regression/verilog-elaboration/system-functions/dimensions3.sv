module main;

  logic [3:0] array [7:0];

  // at most one dimension can be given
  assert final ($size(array, 1, 2) == 8);

endmodule
