// named argument binding and default argument values (13.5.3, 13.5.4)
module top;
  function int f(int a, int b = 2, int c = 3);
    return 100 * a + 10 * b + c;
  endfunction
  initial begin
    $display("%0d", f(1));
    $display("%0d", f(.a(1), .c(5)));
    $display("%0d", f(1, .b(4)));
    $display("%0d", f(.c(9), .b(8), .a(7)));
    $display("%0d", f(4, , 6));
  end
endmodule
