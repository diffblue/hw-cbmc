// 6.5: the example of the standard; abc.A[7:3] overlaps abc.A[3:0]
module top;
  struct { bit [7:0] A; bit [7:0] B; byte C; } abc;
  logic clk, sel;
  assign abc.C = sel ? 8'hBE : 8'hEF;
  assign abc.A[3:0] = 4'h5;
  always @(posedge clk) abc.B <= abc.B + 1;
  always @(posedge clk) abc.A[7:3] <= !abc.B[7:3];
endmodule
