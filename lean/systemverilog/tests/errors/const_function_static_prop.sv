// a static function that reads a static property is not a constant
// function (13.4.3)
class C;
  static int count = 3;
  static function int f(int x);
    return x + count;
  endfunction
endclass
module top;
  bit a [C::f(1)];
endmodule
