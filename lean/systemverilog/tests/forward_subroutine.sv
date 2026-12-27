// A function may be called before its declaration (23.8), also when its
// signature uses a type declared in the scope (which is not yet known
// when the subroutines of the scope are predeclared).
module forward_subroutine #(parameter int N = 2) (input int k, output int o);
  typedef int unsigned lists_t [N];
  lists_t L;
  assign L = getl(k);
  assign o = f(k) + int'(L[1]);
  function automatic int f(input int x); return x + 1; endfunction
  function automatic lists_t getl(input int unsigned seed);
    lists_t r;
    foreach (r[i]) r[i] = seed + i;
    return r;
  endfunction
endmodule
