// An index of an associative array with x or z bits is invalid (1800-2017
// 7.8.6): a write has no effect, and a read yields the value of an entry
// that does not exist.

module main;

  typedef enum logic [1:0] { RED, GREEN } color_t;

  int a[int];                      // 2-state index: x is not 0
  int d[int] = '{default: 7};
  int l[logic [3:0]];              // 4-state index
  int e[color_t];
  int w[*];
  int s[string];
  int n[int][int];
  int f[int][2];
  logic [7:0] v[int];
  int c[int] = '{'x: 1, 32'hz: 2, 3: 3, default: 4};
  logic [3:0] x = 4'b1x00;
  color_t cx;
  int r;

  function automatic void set(output int o);
    o = 5;
  endfunction

  function automatic void add(ref int r);
    r += 3;
  endfunction

  initial begin
    a[0] = 10;

    // writes
    a['x] = 1;
    a[4'bz] = 1;
    a[x] = 1;
    l[x] = 1;
    l[4'bxxxx] = 1;
    e[cx] = 1;
    w[x] = 1;
    s[8'bx] = 1;
    $display("write: %0d %0d, %0d %0d %0d %0d", a.num(), a[0],
      l.num(), e.num(), w.num(), s.num());

    // reads
    $display("read: %0d %0d %0d %0d %0d", a[x], d[x], l[x], e[cx], w[x]);

    // reads and writes, and writes of a part
    r = a[x]++;
    $display("a[x]++: %0d", r);
    ++a[x];
    d[x] += 2;
    v[x][3:0] = 1;
    f[x][1] = 1;
    n[x][1] = 1;
    n[1][x] = 1;
    $display("part: %0d %0d %0d %0d %0d, %0d", a.num(), d.num(), v.num(),
      f.num(), n.num(), a[0]);

    // methods
    a.delete(x);
    $display("methods: %0d %0d %0d", a.exists(x), a.exists(0), a.num());

    // literals
    $display("literal: %0d %0d %0d", c.num(), c[3], c[0]);

    // arguments
    set(a[x]);
    add(a[x]);
    {a[x], a[1]} = {32'd1, 32'd2};
    $display("arguments: %0d %0d %0d", a.num(), a[0], a[1]);

    // nonblocking assignments: the index is evaluated now
    a[x] <= 8;
    a[x[3:2]] <= 9;
    x = 0;
    #1 $display("nonblocking: %0d %0d", a.num(), a[0]);
    a[x] = 11;
    $display("valid: %0d %0d", a.num(), a[0]);
  end

endmodule
