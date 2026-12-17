// a static const property is not a parameter (13.4.3)
class C;
  static const int K = 3;
  static function int f();
    return K;
  endfunction
endclass
module top;
  bit a [C::f()];
endmodule
