// a constant function refers only to parameters, functions and its own
// variables (13.4.3)
module const_function_global;
  int g = 3;
  function automatic int f(int x);
    return x + g;
  endfunction
  logic [f(1):0] x;
endmodule
