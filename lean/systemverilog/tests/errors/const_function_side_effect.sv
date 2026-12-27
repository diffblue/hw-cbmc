// a constant function assigns only its own variables (13.4.3)
module const_function_side_effect;
  int g;
  function automatic int f(int x);
    g = x;
    return x;
  endfunction
  logic [f(1):0] x;
endmodule
