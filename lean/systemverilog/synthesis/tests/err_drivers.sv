// Two procedures drive the same variable, two continuous assignments the
// same net: rejected (only the first driver is synthesized).
module err_drivers(input logic clk, a, b, output logic q, output wire w);
  always @(posedge clk) q <= a;
  always @(posedge clk) q <= b;
  assign w = a;
  assign w = b;
endmodule
