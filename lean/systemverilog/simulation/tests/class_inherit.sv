// 8.13-8.22: inheritance, super, virtual methods, abstract classes
virtual class Shape;
  string name;
  function new(string n); name = n; endfunction
  pure virtual function int area();
  virtual function string describe();
    return $sformatf("%s area=%0d", name, area());
  endfunction
  function string kind(); return "shape"; endfunction
endclass

class Rect extends Shape;
  int w, h;
  function new(int w_, int h_);
    super.new("rect");
    w = w_; h = h_;
  endfunction
  virtual function int area(); return w * h; endfunction
  function string kind(); return "rect"; endfunction
endclass

class Square extends Rect;
  function new(int s);
    super.new(s, s);
    name = "square";
  endfunction
  virtual function string describe();
    return {"[", super.describe(), "]"};
  endfunction
endclass

class Base;
  int x = 1;
  function new(); $display("Base::new x=%0d", x); endfunction
endclass
class Derived extends Base;
  int y = 2;
  function new(); $display("Derived::new x=%0d y=%0d", x, y); endfunction
endclass
class Derived2 extends Derived;
  int x = 7;   // hides Base::x (8.14)
  function new(); super.new(); $display("Derived2::new x=%0d super.x=%0d", x, super.x); endfunction
  function int base_x(); return super.x; endfunction
endclass

class WithArgs extends Base;
  function new(int a); $display("WithArgs %0d", a); endfunction
endclass
class Implicit extends WithArgs(42);
  function new(); $display("Implicit"); endfunction
endclass

module m;
  Shape s;
  Rect r;
  Square sq;
  Base b;
  Derived2 d2;
  initial begin
    r = new(3, 4);
    sq = new(5);
    s = r;
    $display("%s | %s | %s", s.describe(), s.kind(), r.kind());
    s = sq;
    $display("%s | %s | %s", s.describe(), s.kind(), sq.kind());
    r = sq;
    $display("%s %s", r.kind(), r.describe());
    d2 = new;
    b = d2;
    $display("%0d %0d %0d", b.x, d2.x, d2.base_x());
    begin
      Implicit i;
      i = new;
    end
    // $cast (8.16)
    s = r;
    if ($cast(sq, s)) $display("cast to Square ok %0d", sq.area());
    s = Rect'(new(1, 2));
    r = null;
    if (!$cast(sq, s)) $display("cast to Square fails");
    if ($cast(r, s)) $display("cast to Rect ok %0d", r.area());
    s = null;
    if ($cast(r, s)) $display("null cast ok %b", r == null);
  end
endmodule
