// Triple-quoted string literals (IEEE 1800-2023 5.9)
module main;

  // a newline in the literal is a newline in the string
  initial $display("[%s]", """a
b""");

  // an unescaped double quote
  initial $display("[%s]", """x"y""");

  // two consecutive double quotes
  initial $display("[%s]", """x""y""");

  // escape sequences work as in other string literals
  initial $display("[%s]", """a\tb""");

endmodule
