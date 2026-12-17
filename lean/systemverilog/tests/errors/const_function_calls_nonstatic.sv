// a static function that calls a method that is not static
class C;
  function int g(int x);
    return x;
  endfunction
  static function int f(int x);
    return g(x);
  endfunction
endclass
module top;
  bit a [C::f(1)];
endmodule
