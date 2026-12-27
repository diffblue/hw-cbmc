// a constant function calls only the system functions of constant
// expressions (11.2.1, 13.4.3)
module const_function_sysfun;
  function automatic int f(int x);
    return x + $random;
  endfunction
  logic [f(1):0] x;
endmodule
