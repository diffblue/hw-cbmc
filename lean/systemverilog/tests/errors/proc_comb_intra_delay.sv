// the timing control of a blocking assignment blocks (9.2.2.2.2)
module m(input logic b, output logic a);
  always_comb a = #1 b;
endmodule
