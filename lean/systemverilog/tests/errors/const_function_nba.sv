// a constant function does not schedule events (13.4.3)
module const_function_nba;
  function automatic int f(int x);
    int y;
    y <= x;
    return x;
  endfunction
  logic [f(1):0] x;
endmodule
