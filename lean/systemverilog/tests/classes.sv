// Classes (Clause 8)
package shapes;
  virtual class shape;
    protected string name;
    function new(string n); name = n; endfunction
    pure virtual function real area();
    virtual function string describe();
      return {name, " shape"};
    endfunction
  endclass

  class rect extends shape;
    real w, h;
    function new(real w, real h);
      super.new("rect");
      this.w = w;
      this.h = h;
    endfunction
    virtual function real area(); return w * h; endfunction
  endclass

  class stack #(type T = int, int DEPTH = 4);
    T items[$];
    static int created = 0;
    function void push(T x);
      if (items.size() < DEPTH) items.push_back(x);
    endfunction
    function T pop(); return items.pop_back(); endfunction
  endclass
endpackage

module class_test;
  import shapes::*;
  initial begin
    shape s;
    rect r;
    stack #(byte, 8) bs;
    stack si;
    real a;
    r = new(2.0, 3.0);
    s = r;
    a = s.area();
    bs = new;
    bs.push(8'd5);
    si = new();
    si.push(42);
    $display("%s %f %0d", s.describe(), a, si.pop());
    if (s != null) $display("non-null");
  end
endmodule
