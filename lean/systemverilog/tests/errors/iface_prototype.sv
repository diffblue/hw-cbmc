interface class I;
  pure virtual function void f(int a);
endclass
class C implements I;
  virtual function void f(byte a);
  endfunction
endclass
