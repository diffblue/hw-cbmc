// 19.5: the initializer of an instance constant that an expression of
// bins uses is not in a fork-join_none with the constructor call of the
// covergroup
class C;
  bit [3:0] m;
  const int k;
  covergroup cov;
    coverpoint m { bins t = (k => 1); }
  endgroup
  function new(int n);
    fork
      this.k = n;
      this.cov = new;
    join_none
  endfunction
endclass
