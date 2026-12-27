module m;
  class A;
    protected function void f(); endfunction
  endclass
  class B extends A;
  endclass
  B b;
  initial begin
    b = new;
    b.f();
  end
endmodule
