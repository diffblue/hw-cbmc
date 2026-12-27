// escape sequences in string literals (5.9.1, Table 5-1): \xdd takes one
// or two hexadecimal digits, \ddd one to three octal digits
module top;
  initial begin
    $display("%h", "\x41\x4g\x7");      // 41 04 67 07
    $display("%h", "\xFf\xa\x0");       // ff 0a 00
    $display("%h", "\101\60\7");        // 41 30 07
    $display("[%s]", "a\tb\\c\"d");
  end
endmodule
