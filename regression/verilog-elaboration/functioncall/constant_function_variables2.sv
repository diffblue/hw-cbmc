module main(input int x);

  // Initial values that are not supported do not matter if the variable is
  // not read.
  function automatic int unsupported_while(int n);
    int i = 0;
    while(i < n)
      i = i + 1;
    unsupported_while = i;
  endfunction

  function automatic int unused(int n, bit t);
    int tab[4] = '{3, 5, 7, 9};
    int a = x;
    int b = a;
    int c = unsupported_while(n);
    unused = n;
    if(t) unused = tab[0] + b + c;
  endfunction

  localparam P0 = unused(4, 0);
  p0: assert final (P0 == 4);

  // 1800-2017 Table 6-7: two-valued variables start with 0
  function automatic int no_initial_value(int n);
    int s;
    int i;
    if(n == 0) s = 0;
    for(i = 0; i < n; i = i + 1)
      s = s + i;
    no_initial_value = s + n;
  endfunction

  localparam P1 = no_initial_value(0);
  localparam P2 = no_initial_value(4);
  p1: assert final (P1 == 0);
  p2: assert final (P2 == 10);

  function automatic real twice(input real r);
    twice = r * 2.0;
  endfunction

  localparam real P3 = twice(1.5);
  p3: assert final (P3 == 3.0);

endmodule
