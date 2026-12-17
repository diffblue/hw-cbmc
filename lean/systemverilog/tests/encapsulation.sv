// local and protected class members (8.18)
module encapsulation;
  class A;
    local int a_loc = 1;
    protected int a_prot = 2;
    int a = 3;
    local function int lf(); return a_loc; endfunction
    function int peer(A other); return other.a_loc + lf(); endfunction
  endclass
  class B extends A;
    protected int b_prot;
    function int f(B other);
      return a_prot + this.a_prot + other.b_prot + other.a_prot + a;
    endfunction
  endclass
  B b;
  int r;
  // a local member of A does not hide a module variable in B
  int a_loc;
  initial begin
    b = new;
    r = b.a + b.f(b) + b.peer(b);
  end
endmodule
