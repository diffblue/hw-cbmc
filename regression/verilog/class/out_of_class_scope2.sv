module main;
  class myClass;
    int a;
    extern function void f(int val);
  endclass

  // 1800-2017 8.24: the body of an out-of-block declaration
  // is in the scope of the class
  function void myClass::f(int val);
    a += val;
  endfunction
endmodule
