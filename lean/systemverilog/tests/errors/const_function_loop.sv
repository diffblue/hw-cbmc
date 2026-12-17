// the evaluation of a constant function call is bounded
module const_function_loop;
  function automatic int f(int x);
    while (x > 0) x = x + 1;
    return x;
  endfunction
  logic [f(1):0] x;
endmodule
