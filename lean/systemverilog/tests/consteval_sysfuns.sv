// Constant system functions and constant functions (11.2.1, 13.4.3):
// $countbits with several control bits (20.9), $unpacked_dimensions
// (20.7), and a constant function with compound assignments (11.4.1).
module top;
  localparam logic [7:0] X = 8'b1010_x01z;
  localparam int C1 = $countbits(X, 1'b1);     // 3 ones
  localparam int C2 = $countbits(X, 'x, 'z);   // one x, one z
  localparam int U0 = $unpacked_dimensions(X); // a packed array: 0
  logic [3:0] arr [2][3];
  localparam int U2 = $unpacked_dimensions(arr);
  function automatic int g(input int n);
    int s;
    s = 0;
    for (int i = 0; i < n; i++) s += i;
    s <<= 1;
    return s;
  endfunction
  localparam int G = g(4);                     // (0+1+2+3) * 2
  logic [C1-1:0] v3;
  logic [G-1:0] v12;
endmodule
