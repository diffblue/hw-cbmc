module m;
  function automatic real f(input real d[]);
    return 0.0;
  endfunction
  nettype real rNet;
  nettype rNet rNet2 with f;
endmodule
