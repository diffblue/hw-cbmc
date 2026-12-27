class C;
  function real f(input real d[]);
    return 0.0;
  endfunction
endclass
module m;
  nettype real rNet with C::f;
endmodule
