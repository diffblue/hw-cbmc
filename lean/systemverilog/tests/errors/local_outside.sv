module m;
  class A;
    local int x;
  endclass
  A a;
  int r;
  initial begin
    a = new;
    r = a.x;
  end
endmodule
