// Unsized literals (5.7.1): at least 32 bits; a number that requires more
// than 32 bits is wider, with a sign bit if it is signed.  The `s`
// designator does not change the bit pattern: 'sh80000000 is a 32-bit
// negative number.
module top;
  initial begin
    $display("%0d %0d", $bits('sh80000000), 'sh80000000);
    $display("%0d %0d", $bits('shc7cf10b7), 'shc7cf10b7);
    $display("%b %b", 'shc7cf10b7 < 2, 'hc7cf10b7 < 2);
    $display("%0d %0d", $bits('sb1), 'sb1);
    $display("%0d %0d", $bits('so37777777777), 'so37777777777);
    $display("%0d %0d", $bits('sd4294967295), 'sd4294967295);
    // more than 32 bits
    $display("%0d %0d", $bits('h7_0000_0000), 'h7_0000_0000);
    $display("%0d %0d", $bits('sh7_0000_0000), 'sh7_0000_0000);
    $display("%0d %0d", $bits('shF_0000_0000), 'shF_0000_0000);
    // simple decimal numbers are positive signed integers
    $display("%0d %0d", $bits(2147483647), 2147483647);
    $display("%0d %0d", $bits(2147483648), 2147483648);
    $display("%0d %0d", $bits(4294967296), 4294967296);
    // sign extension in a wider context
    $display("%h", 'sh80000000 + 40'sh0);
    $display("%h", 'h80000000 + 40'sh0);
    $display("%h", 'sh80000000 + 40'h0);
  end
endmodule
