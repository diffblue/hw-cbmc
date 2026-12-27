module m;
  function int f(int a, int b); return a + b; endfunction
  int r;
  initial r = f(.b(2));
endmodule
