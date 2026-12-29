// 19.5: the initializer of an instance constant that an expression of
// bins uses appears before the constructor call of the covergroup
class C;
  bit [3:0] m;
  const int k;
  covergroup cov;
    coverpoint m { bins lo = {[0:k]}; }
  endgroup
  function new(int n);
    cov = new;
    k = n;
  endfunction
endclass
