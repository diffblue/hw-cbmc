// the timing control of a blocking assignment is a blocking timing control
// (9.2.2.4)
module m(input logic clk, d, output logic q);
  always_ff @(posedge clk) q = #1 d;
endmodule
