module main;
  logic [7:0] m [3:0], n [1:0];

  // a slice of an unpacked array
  assign n = m[0:1];
endmodule
