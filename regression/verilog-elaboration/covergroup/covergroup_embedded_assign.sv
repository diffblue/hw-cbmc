// 19.4: an embedded covergroup variable may only be assigned in the
// new method
class C;
  bit [1:0] x;
  covergroup cov;
    coverpoint x;
  endgroup
  function new();
    cov = new;
  endfunction
  function void again();
    cov = new;
  endfunction
endclass
