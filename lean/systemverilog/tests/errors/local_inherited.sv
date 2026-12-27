class A;
  local int x;
endclass
class B extends A;
  function int f(); return x; endfunction
endclass
