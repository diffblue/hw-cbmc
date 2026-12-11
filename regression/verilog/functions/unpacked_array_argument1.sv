module main;
  function int first(int a [2:0]);
    return a[2];
  endfunction
  int b [2:0] = '{1, 2, 3};
  always assert property (first(b) == 1);
endmodule
