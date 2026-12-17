// only tasks, void functions and system tasks can be called on a match (16.11)
module m(input logic a, b);
  function int f(int v); return v; endfunction
  sequence s;
    (a, f(1)) ##1 b;
  endsequence
endmodule
