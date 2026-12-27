// Assignments to and reads of bit-selects and part-selects of vectors with
// decreasing, offset and increasing ranges (1800-2017 7.4.1, 11.5.1).
// Bits outside of the vector are not written.
module top;
  reg [7:0] x = 0;
  reg [8:1] y = 0;
  reg [0:7] z = 0;
  reg signed [7:0] s = 0;
  integer i = 2;
  reg [3:0] r;
  initial begin
    x[0] = 1; x[7:6] = 2'b11; x[2+:2] = 2'b10; x[5-:1] = 1;
    $display("%b", x);
    y[1] = 1; y[8:7] = 2'b10; y[i+:2] = 2'b11;
    $display("%b", y);
    z[0] = 1; z[6:7] = 2'b01; z[i+:3] = 3'b101;
    $display("%b", z);
    s[7] = 1;
    $display("%0d", s);
    x[i+7] = 1; x[i+5+:2] = 2'b00;
    $display("%b", x);
    r = x[7:4]; $display("%b", r);
    r = y[4-:4]; $display("%b", r);
    r = z[0:3]; $display("%b", r);
    r = z[i]; $display("%b", r);
  end
endmodule
