// A variable wider than the synthesis limit (2^20 bits): `W - 1` of an
// unsigned parameter 0 is 2^32 - 1.  The instance is reported and not
// synthesized; the other instances are.
module wide #(parameter int unsigned W = 0) (input [W-1:0] a, output y);
  assign y = a[0];
endmodule

module err_wide(input x, output y, output z);
  wide u(.a(x), .y(y));
  assign z = !x;
endmodule
