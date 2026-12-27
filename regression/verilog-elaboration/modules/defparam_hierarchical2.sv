module leaf;
  parameter P = 0;
  wire [7:0] value = P;
endmodule

module main;
  mid m();
  defparam m.l.P = 1;
  p0: assert final (m.l.value == 2);
endmodule

module mid;
  leaf l();

  // The last defparam in the source text has priority (1800-2017 23.10.1).
  defparam l.P = 2;
endmodule
