module main(input clk, input [7:0] d);
  reg [7:0] B [3:0];
  wire [15:0] A [0:3];
  assign A = B;
  always @(posedge clk) B[0] <= d;
  p0: assert property (A[3] == B[0]);
endmodule
