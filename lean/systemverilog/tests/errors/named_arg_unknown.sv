module m;
  function int f(int a, int b = 2); return a + b; endfunction
  int r;
  initial r = f(.a(1), .c(2));
endmodule
