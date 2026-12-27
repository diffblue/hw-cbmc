// Interface classes (8.26): implements, extends of interface classes,
// type access, partial implementation by a virtual class, diamonds,
// parameterized interface classes, package-qualified class names.
package pkg;
  interface class PBar;
    pure virtual function int get();
  endclass
  class PBase #(int X = 0);
    int x = X;
  endclass
endpackage

interface class ihello;
  typedef int int_t;
  pure virtual function void hello(int_t val);
endclass

interface class ihello_ex extends ihello;
  pure virtual function void hello_ex(int_t v1, int_t v2);
endclass

interface class itest;
  pure virtual task run;
endclass

interface class ic1 #(type T = logic);
  pure virtual function void fn1(T a);
endclass

interface class ic2 #(type T = logic);
  pure virtual function void fn2(T a);
endclass

interface class ic3 #(type TYPE = logic) extends ic1 #(TYPE), ic2 #(TYPE);
  typedef TYPE T;
endclass

interface class Bar #(parameter N);
endclass

class base;
  function void method();
  endfunction
endclass

class Hello extends base implements ihello_ex, itest;
  virtual function void hello(ihello::int_t val);
  endfunction
  virtual function void hello_ex(int v1, int v2);
  endfunction
  virtual task run;
  endtask
endclass

virtual class Partial implements ihello;
  pure virtual function void hello(int val);
endclass

class Full extends Partial;
  virtual function void hello(int val);
  endfunction
endclass

class Foo implements pkg::PBar, Bar #(3);
  virtual function int get();
    return 1;
  endfunction
endclass

class Q extends pkg::PBase #(5);
endclass

module top;
  Hello h;
  ihello ih;
  itest it;
  Full f;
  initial begin
    h = new;
    ih = h;
    it = h;
    ih.hello(1);
    f = new;
    ih = f;
  end
endmodule
