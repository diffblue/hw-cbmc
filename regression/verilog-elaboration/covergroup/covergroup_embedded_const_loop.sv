// 19.5: the initializer of an instance constant that an expression of
// bins uses is not in the body of a loop with the constructor call of
// the covergroup
class C;
  bit [3:0] m;
  const int k;
  covergroup cov;
    coverpoint m { bins lo[] = {[0:3]} with (item < k); }
  endgroup
  function new(int n);
    repeat (1) begin
      k = n;
      cov = new;
    end
  endfunction
endclass
