// What is not in the implicit sensitivity list (IEEE 1800-2017 9.2.2.2.1):
// variables that are only written, expressions that are also written, and
// variables that are declared in the block or in a function.  The
// expressions are compared by their longest static prefixes (11.5.3).

module top;
  typedef struct { int x; int y; } s_t;

  int i, j, start, g;
  int runs1, runs2, runs3, runs4, runs5;
  s_t a[0:1], d[0:1];
  int u, v, q[0:3], r[0:3], sum, t[0:3], m[0:3], n, l;
  bit nb, z;
  logic [3:0] c;

  task automatic set(output int o); o = 1; endtask
  function automatic int f(); int j; j = 1; return j; endfunction

  // targets are not read
  always @* begin
    runs1++;
    {a[i].x, u} = 64'h1_00000002;
    set(v);
  end

  // j is written in the block
  always @* begin
    runs2++;
    for (j = 0; j < 4; j++) t[j] = start + j;
  end

  // the variables of the loop and of the function hide those of the module
  always_comb begin
    runs3++;
    for (int i = start; i < 4; i++) q[i] = i;
    l = f();
  end

  // r[0] and d[0].x are written, r[1] and d[0].y are only read
  assign r[1] = g;
  assign d[0].y = g;
  always_comb begin
    r[0] = 7;
    {d[0].x, r[2]} = 64'h1_00000002;
    sum = r[1] + d[0].y;
  end

  // each block reads the bit that the previous one writes
  assign c[0] = g[0];
  for (genvar k = 1; k < 4; k++) always_comb c[k] = !c[k-1];

  // m[0:2] overlaps with m[2]
  always_comb begin
    runs4++;
    m[0:2] = '{g, g, g};
    n = m[2];
  end

  // the block does not trigger itself
  always_comb begin
    runs5++;
    {nb, z} <= {~nb, 1'b0};
  end

  initial begin
    #1 $display("time 0:  %0d %0d %0d %0d %0d", runs1, runs2, runs3, runs4, runs5);
    i = 1;
    #1 $display("i:       %0d %0d %0d %0d %0d", runs1, runs2, runs3, runs4, runs5);
    start = 1;
    #1 $display("start:   %0d %0d %0d %0d %0d", runs1, runs2, runs3, runs4, runs5);
    g = 5;
    #1 $display("g:       %0d %0d %0d %0d %0d", runs1, runs2, runs3, runs4, runs5);
    $display("sum, n:  %0d %0d", sum, n);
    $display("chain:   %b", c);
    j = 100; u = 100; v = 100; a[0].x = 100;
    #1 $display("written: %0d %0d %0d %0d %0d", runs1, runs2, runs3, runs4, runs5);
  end
endmodule
