// 6.5: the longest static prefix of m[i] is m (11.5.3), which includes
// the element m[0] that is assigned continuously
module top;
  logic [7:0] m [4];
  int i;
  assign m[0] = 1;
  always @* m[i] = 2;
endmodule
