// static members through typedef'd class scopes (8.25.1), static
// inheritance, waiting for a property, hierarchical use of handles
class A;
  static int cnt = 5;
  static function int f(); return 1; endfunction
  bit done;
  int n;
  task finish(int v); #3 n = v; done = 1; endtask
endclass
class A2 extends A;
  static function int h(); return f() + cnt; endfunction
endclass
class B #(type T = A);
  typedef T base_t;
  static function int g(); return base_t::f() + base_t::cnt; endfunction
endclass

module m;
  A a = new;
  A2 a2 = new;
  initial begin
    $display("%0d %0d %0d %0d", B#(A)::g(), A2::h(), A2::cnt, a2.cnt);
    A2::cnt = 9;
    $display("%0d %0d", A::cnt, a.cnt);
    fork a.finish(7); join_none
    wait (a.done);
    $display("%0t done n=%0d", $time, a.n);
  end
  always @(a2.n) $display("%0t n changed to %0d", $time, a2.n);
  initial #2 a2.n = 4;
endmodule
