module main;

  function automatic int f(int a, int b);
    f = a * 10 + b;
  endfunction

  // A call in an argument does not change the arguments of the outer call.
  localparam P0 = f(10, f(5, 2));
  localparam P1 = f(f(f(1, 1), 2), 3);
  p0: assert final (P0 == 152);
  p1: assert final (P1 == 1123);

  // 1800-2017 13.4.3: an invocation of a constant function has no effect on
  // the initial values of the variables in other invocations.
  function automatic int count(int n);
    int v = 1, w;
    w = v + n;
    v = w;
    count = v;
  endfunction

  localparam P2 = count(2);
  localparam P3 = count(3);
  p2: assert final (P2 == 3);
  p3: assert final (P3 == 4);

  // a call in the body of a constant function
  function automatic int twice(int n);
    int v;
    v = f(n, 0);
    twice = v + n;
  endfunction

  localparam P4 = twice(3);
  p4: assert final (P4 == 33);

  // the inner call must not provide the first argument of the outer call
  p5: assert final (P0 == 102);

endmodule
