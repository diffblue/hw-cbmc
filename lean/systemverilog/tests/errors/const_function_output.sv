// a constant function has no output arguments (13.4.3)
module const_function_output;
  function automatic int f(input int x, output int y);
    y = x;
    return x;
  endfunction
  int y;
  logic [f(3, y):0] x;
endmodule
