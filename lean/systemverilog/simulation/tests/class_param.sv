// 8.25: parameterized classes; 8.23 nested classes; 8.12 shallow copy;
// 8.26 interface classes; 8.24 extern methods; enums in classes
class Stack #(type T = int, int N = 4);
  T items[$];
  function bit push(T v);
    if (items.size() >= N) return 0;
    items.push_back(v);
    return 1;
  endfunction
  function T pop(); return items.pop_back(); endfunction
  static function int capacity(); return N; endfunction
endclass

class Pair #(type A = int, type B = A);
  A a; B b;
  function new(A a_, B b_); a = a_; b = b_; endfunction
endclass

class Outer;
  int v = 3;
  class Inner;
    int w;
    function new(int w_); w = w_; endfunction
    function int twice(); return 2 * w; endfunction
  endclass
  static function int mk(int k); Inner i = new(k); return i.twice(); endfunction
endclass

interface class Printable;
  pure virtual function string show();
endclass
interface class Sizable;
  pure virtual function int size();
endclass
class Item implements Printable, Sizable;
  int n;
  function new(int n_); n = n_; endfunction
  virtual function string show(); return $sformatf("item%0d", n); endfunction
  virtual function int size(); return n * 10; endfunction
endclass

class Ext;
  int a;
  extern function int twice();
  typedef enum {RED = 3, GREEN, BLUE} color_t;
  color_t c = GREEN;
endclass
function int Ext::twice(); return 2 * a; endfunction

class Copyable;
  int a = 1;
  int arr[2] = '{5, 6};
  Ext e;
endclass

module m;
  Stack#(int, 2) s2;
  Stack#(string) ss;
  Stack st;
  Pair#(int) p;
  Pair#(string, int) q;
  Printable pr;
  Sizable sz;
  Item it;
  Ext x;
  Copyable c1, c2;
  initial begin
    s2 = new; ss = new; st = new;
    $display("%b %b %b", s2.push(1), s2.push(2), s2.push(3));
    $display("%0d %0d %0d", s2.pop(), Stack#(int, 2)::capacity(), st.capacity());
    void'(ss.push("a")); void'(ss.push("b"));
    $display("%s %0d", ss.pop(), ss.items.size());
    p = new(3, 4); q = new("k", 9);
    $display("%0d %0d %s %0d", p.a, p.b, q.a, q.b);
    $display("%0d", Outer::mk(21));
    it = new(4);
    pr = it; sz = it;
    $display("%s %0d", pr.show(), sz.size());
    if ($cast(sz, pr)) $display("interface cast ok");
    x = new; x.a = 21;
    $display("%0d %0d %0d", x.twice(), x.c, x.RED);
    c1 = new;
    c1.e = x;
    c2 = new c1;
    c1.a = 100; c1.arr[0] = 77;
    $display("%0d %0d %0d %b", c2.a, c2.arr[0], c2.arr[1], c2.e == x);
  end
endmodule
