module top;
  function int f(); return 1; endfunction
  int j;
  initial j = top.f;
endmodule
