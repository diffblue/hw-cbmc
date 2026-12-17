// 6.5: multiple continuous assignments to abc.C
module top;
  struct { bit [7:0] A; bit [7:0] B; byte C; } abc;
  logic sel;
  assign abc.C = sel ? 8'hBE : 8'hEF;
  assign abc.A = 0;
  assign abc.C = sel ? 8'hDE : 8'hED;
endmodule
