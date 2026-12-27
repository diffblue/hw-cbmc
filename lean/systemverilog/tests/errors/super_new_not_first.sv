class B;
  int x;
  function new(int a);
    x = a;
  endfunction
endclass
class D extends B;
  int y;
  function new();
    y = 1;
    super.new(y);
  endfunction
endclass
