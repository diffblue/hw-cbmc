// a static function with an output argument is not a constant function
class C;
  static function int f(int x, output int y);
    y = x;
    return x;
  endfunction
endclass
module top;
  int y;
  bit a [C::f(1, y)];
endmodule
