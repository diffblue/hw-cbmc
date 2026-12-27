// a method called through a class handle is not a constant function call
class C;
  static function int f(int x);
    return x + 1;
  endfunction
endclass
module top;
  C h;
  bit a [h.f(1)];
endmodule
