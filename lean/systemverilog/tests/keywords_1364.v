// In 1364-2005 (the default for .v files), SystemVerilog keywords are
// identifiers (22.14).
module m;
  wire logic, bit;
  assign logic = bit;
endmodule
