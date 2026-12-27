module m;
  function automatic real f(input real d);
    return d;
  endfunction
  nettype real rNet with f;
endmodule
