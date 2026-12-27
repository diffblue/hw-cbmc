module sub;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;

  // The loop generate blocks are separate hierarchies. This is the example
  // in 1800-2017 23.10.1.
  for(genvar i = 0; i < 3; i++) begin : somename
    sub my_sub();
    defparam somename[i + 1].my_sub.P = i;
  end

endmodule
