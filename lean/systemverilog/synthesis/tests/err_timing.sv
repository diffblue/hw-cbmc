// Procedures with timing controls inside, wait and fork are not
// synthesized; an initial block with delays only sets initial values.
module err_timing(input logic clk, a, output logic q, output logic r);
  always begin
    @(posedge clk) q <= a;
    @(posedge clk) q <= ~a;
  end
  initial begin
    r = 1'b0;
    #5 r = 1'b1;
  end
endmodule
