// passing by reference is illegal in a subroutine with a static
// lifetime (13.5.2)
module m;
  function static int f(ref int x);
    return x;
  endfunction
endmodule
