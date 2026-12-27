module m;
  function int f(int a, int b); return a + b; endfunction
  int r;
  initial r = f(.a(1), 2);
endmodule
