// 19.5: a function in a covergroup_expression may have const ref
// arguments, but no other ref arguments
module m;
  logic [3:0] a;
  function automatic int ok(const ref int i);
    return i + 1;
  endfunction
  function automatic int f(ref int i);
    return i + 1;
  endfunction
  covergroup cg (int n);
    coverpoint a { bins b[] = {[0:ok(n)]} with (item < f(n)); }
  endgroup
endmodule
