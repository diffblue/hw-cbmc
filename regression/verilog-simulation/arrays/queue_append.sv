// A write to the element after the last one of a queue, Q[$+1], appends an
// element (1800-2017 7.10.1). Writes to other elements that do not exist
// have no effect.

module main;

  typedef struct { int a; logic [3:0] b; } st_t;

  int q[$];
  int o[$];
  st_t s[$];
  int f[$][3];
  logic [7:0] v[$];
  int n[$][$];
  int m[string][$];
  int k[$][string];
  int nb[$];
  int g[$];
  int i;
  logic [3:0] x = 'x;

  function automatic void set(output int o);
    o = 5;
  endfunction

  function automatic void add(ref int r);
    r += 3;
  endfunction

  function automatic void nothing(ref int r);
  endfunction

  function automatic int constant();
    int p[$];
    st_t t[$];
    p[0] = 1;
    p[1] = 2;
    p[3] = 100;
    p[-1] = 100;
    t[0].a = 40;
    return p[0] * 1000 + p[1] * 100 + t[0].a + p[2] + p[3];
  endfunction

  localparam int C = constant();
  logic [C-1:0] bits;

  initial begin
    // append, also a value that is the default of the type
    q[0] = 1;
    q[1] = 0;
    q[$+1] = 3;
    q[$ + 1] = 4;
    $display("append: %p", q);

    // no effect
    q[5] = 9;
    q[$+2] = 9;
    q[-1] = 9;
    q[x] = 9;
    $display("ignored: %p", q);

    // existing elements
    q[$] = 5;
    q[$-1] += 10;
    q[q[0]] = 7;
    q[(q[$] > 4) ? $ : 0]++;
    $display("existing: %p, %0d %0d", q, q[$-1], q[$+1]);

    // the element after the last one is not changed by a read
    $display("read: %0d %0d", q[4], q.size());
    q[4]++;
    q[$+1] += 2;
    $display("read and write: %p", q);

    // a part of a new element
    s[0].a = 1;
    s[$+1].b[0] = 1;
    f[0][2] = 1;
    f[2][2] = 1;
    v[0][3:0] = 4'h5;
    $display("part: %0d %0d %b %b", s.size(), s[0].a, s[0].b, s[1].b);
    $display("part: %p %0d %b", f, v.size(), v[0]);

    // nested arrays
    n[0][0] = 1;
    n[0][$+1] = 2;
    n[$+1][0] = 3;
    n[1][$+2] = 4;
    m["a"][0] = 5;
    m["a"][$+1] = 6;
    k[0]["b"] = 7;
    k[0]["c"]++;
    $display("nested: %p %0d %0d %0d", n, m["a"].size(), m["a"][1], m.num());
    $display("nested: %0d %0d %0d", k.size(), k[0]["b"], k[0]["c"]);

    // arguments
    set(o[0]);
    add(o[1]);
    nothing(o[2]);
    {o[$+1], i} = {32'd6, 32'd0};
    $display("arguments: %p", o);

    // nonblocking assignments: the index is evaluated now, the element is
    // appended at the update
    nb[0] <= 1;
    nb[1] <= 2;
    nb[$+1] <= 3;
    nb[3] <= 4;
    g[0] = 1;
    g[$+1] <= 2;
    g.delete();
    $display("before: %0d", nb.size());
    #1 $display("nonblocking: %p %0d", nb, g.size());

    $display("constant: %0d %0d", C, $bits(bits));
  end

endmodule
