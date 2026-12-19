// Bit-selects and part-selects in the arguments of $display, for vectors
// with decreasing, offset and increasing ranges (1800-2017 7.4.1, 11.5.1).
module top;
  reg [7:0] x = 8'b10100101;
  reg [8:1] y = 8'b10100101;
  reg [0:7] z = 8'b10100101;
  initial begin
    $display("%b %b %b", x[0], x[7:4], x[1+:3]);
    $display("%b %b %b", y[1], y[8:5], y[2+:3]);
    $display("%b %b %b", z[0], z[0:3], z[1+:3]);
  end
endmodule
