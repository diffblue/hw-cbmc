// the timing control of a blocking assignment blocks: not in a function
// (13.4.4)
module m;
  logic a, b;
  function void f;
    a = #1 b;
  endfunction
endmodule
