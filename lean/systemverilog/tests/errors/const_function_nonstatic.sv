// a method that is not static is not a constant function (13.4.3, 8.10)
class C;
  function int f(int x);
    return x + 1;
  endfunction
endclass
module top;
  bit a [C::f(1)];
endmodule
