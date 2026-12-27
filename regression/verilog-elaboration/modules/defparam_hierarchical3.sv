module leaf;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module mid;
  leaf l();
endmodule

module main;
  mid m();

  // leaf has no parameter Q (1800-2017 23.10.1)
  defparam m.l.Q = 1;
endmodule
