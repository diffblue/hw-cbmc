// Assignments of dynamically sized arrays to fixed-size arrays of the
// same number of elements (IEEE 1800-2017 7.6).

module sub(input int x[4]);
  initial #1 $display("port:       %p", x);
endmodule

module top;
  typedef struct { int m[4]; int k; } s_t;
  typedef int four_t[4];

  int f[4], r[3:0], m[2][4], d[], q[$];
  int c[4], n[4];
  s_t s;

  // allocated at time 0 by the initial procedure
  sub u(d);
  assign c = d;
  always_comb n = d;

  function automatic four_t by_return(int x[]);
    return x;
  endfunction

  function automatic void by_output(output int x[]);
    x = '{9, 8, 7, 6};
  endfunction

  // a constant function (13.4.3)
  function automatic int g();
    int a[] = '{1, 2, 3, 4};
    int b[3:0];
    b = a;
    a = '{1, 2};
    return b[3] * 10 + a.size();
  endfunction

  localparam int G = g();

  initial begin
    d = new[4];
    foreach (d[i]) d[i] = i + 1;
    #1 $display("continuous: %p", c);
    $display("comb:       %p", n);

    // elements correspond from left to right
    f = d; r = d;            $display("ranges:     %p %0d %0d", f, r[3], r[0]);
    q = '{5, 6, 7, 8, 9};
    f = q[1:4];              $display("queue:      %p", f);
    f = d[0+:4];             $display("slice:      %p", f);
    f <= q[0:3];
    #1                       $display("NBA:        %p", f);
    s.m = d; m[1] = d;       $display("nested:     %p %p", s, m);
    f = {q[0:1], 3, 4};      $display("concat:     %p", f);
    f = by_return(q[1:4]);   $display("return:     %p", f);
    by_output(f);            $display("output:     %p", f);

    // dynamically sized targets take the size of the source
    q = f; d = f;            $display("resize:     %0d %0d", q.size(), d.size());
    q = '{1, 2};             $display("resize:     %0d", q.size());
    $display("constant:   %0d", G);
  end
endmodule
