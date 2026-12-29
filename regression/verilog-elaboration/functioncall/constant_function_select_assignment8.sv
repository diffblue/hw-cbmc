module main;

  function automatic int unsupported_while(int n);
    int i = 0;
    while(i < n)
      i = i + 1;
    unsupported_while = i;
  endfunction

  // The initial value of v is not supported, and hence the other bits of v
  // are unknown.
  function automatic int f(int n);
    int v = unsupported_while(n);
    v[0] = 1;
    f = v;
  endfunction

  localparam P = f(4);

  p0: assert final (P == 1);

endmodule
