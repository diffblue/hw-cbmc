interface class I;
  pure virtual function void f();
endclass
interface class J;
  pure virtual function int f();
endclass
class C implements I, J;
  virtual function void f();
  endfunction
endclass
