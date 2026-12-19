// a port declared in the port list of a function cannot be declared
// again in its body (23.9); old-style ports can (13.3, see subroutines.sv)
module m;
  function automatic int f(input a);
    int a;
    return 0;
  endfunction
endmodule
