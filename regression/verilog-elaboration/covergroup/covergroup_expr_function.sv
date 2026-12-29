// 19.5: a function in a covergroup_expression has no output or non-const
// ref arguments
module m;
  logic [3:0] a;
  function automatic int f(input int i, output int o);
    o = i;
    return i + 1;
  endfunction
  covergroup cg (int n);
    coverpoint a { bins b = {f(1, n)}; }
  endgroup
endmodule
