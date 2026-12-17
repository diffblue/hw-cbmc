// an elaboration severity task in a constant function (13.4.3, 20.10.1)
module const_function_fatal;
  function automatic int f(int x);
    if (x > 2) $error("too large");
    return x;
  endfunction
  logic [f(3):0] x;
endmodule
