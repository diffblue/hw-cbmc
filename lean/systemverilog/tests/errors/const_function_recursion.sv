// the recursion of constant function calls is bounded
module const_function_recursion;
  function automatic int f(int x);
    return f(x + 1);
  endfunction
  logic [f(1):0] x;
endmodule
