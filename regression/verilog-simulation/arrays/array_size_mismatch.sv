// The number of elements of the source and of a fixed-size target shall be
// equal; for a dynamically sized source, this is a run-time error
// (IEEE 1800-2017 7.6).  One case for each .desc file.

module top;
  typedef struct { int m[4]; int k; } s_t;
  typedef int four_t[4];

  int f[4], m[2][4], d[] = '{1, 2, 3}, q[$] = '{1, 2, 3, 4, 5};
  s_t s;

  function automatic void by_input(int x[4]);
    $display("not reached");
  endfunction

  function automatic void by_output(output int x[]);
    x = '{1, 2, 3};
  endfunction

  function automatic four_t by_return(int x[]);
    return x;
  endfunction

`ifdef CONTINUOUS
  assign f = d;
`endif

`ifdef INITIALIZER
  int g[4] = d;
`endif

`ifdef CONSTANT
  function automatic int c();
    int a[] = '{1, 2, 3};
    int b[4];
    b = a;
    return b[0];
  endfunction

  logic [c():0] v;
`endif

  initial begin
    $display("start");
`ifdef BLOCKING
    f = d;
`elsif QUEUE
    f = q;
`elsif SLICE
    f = q[0:1];
`elsif NONBLOCKING
    f <= d;
`elsif MEMBER
    s.m = d;
`elsif ROW
    m[1] = d;
`elsif PATTERN
    m = '{default: d};
`elsif LOCAL
    begin
      automatic int g[4] = d;
      $display("not reached");
    end
`elsif INPUT
    by_input(d);
`elsif OUTPUT
    by_output(f);
`elsif RETURN
    f = by_return(d);
`endif
    #1 $display("not reached");
  end
endmodule
