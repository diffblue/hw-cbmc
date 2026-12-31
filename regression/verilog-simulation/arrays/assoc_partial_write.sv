// A write to a part of an associative array entry that does not exist
// allocates the entry with its initial value first (1800-2017 7.8.7).

module main;

  typedef struct { int x; logic [3:0] y; int z[2]; } st_t;
  typedef struct packed { logic [3:0] hi, lo; } pk_t;

  int f[int][3:0];
  int m[int][2][3];
  st_t s[string];
  pk_t k[int];
  logic [7:0] v[int];
  bit [7:0] v2[int];
  bit [1:0][3:0] v3[int];
  int n[int][string];
  int deep[int][int][2];
  int q[int][$];
  int d[int][];
  string str[int];
  int a[int];
  logic [7:0] nb[int];
  int def[int][2] = '{default: '{7, 8}};
  int c, i;

  function automatic void set(output int o, inout int io);
    o = 5;
    io += 6;
  endfunction

  function automatic void add(ref int r);
    r += 3;
  endfunction

  function automatic void nothing(ref int r);
  endfunction

  initial begin
    // elements of unpacked arrays
    f[5][2] = 1;
    $display("f: %0d %0d %0d", f[5][2], f[5][1], f.num());
    f[6][3]++;
    f[7][0] += 4;
    f[7][1] = 9;
    $display("f: %0d %0d %0d %0d", f[6][3], f[7][0], f[7][1], f.num());
    m[1][1][2] = 3;
    $display("m: %0d %0d", m[1][1][2], m[1][0][0]);

    // members of structures
    s["a"].x = 2;
    s["b"].y[0] = 1;
    s["c"].z[1] = 4;
    $display("s: %0d %b %b %0d %0d", s["a"].x, s["a"].y, s["b"].y,
      s["c"].z[1], s.num());
    k[1].lo = 3;
    $display("k: %b", k[1]);

    // bit- and part-selects of vectors
    v[1][0] = 1;
    v[2][5:4] = 2;
    v[3][4 +: 4] = 7;
    v2[1][3] = 1;
    v3[1][1] = 9;
    v3[2][0][1]++;
    $display("v: %b %b %b %b %b %b", v[1], v[2], v[3], v2[1], v3[1], v3[2]);

    // nested associative arrays, queues, dynamic arrays, strings
    n[1]["x"] = 3;
    n[1]["y"]++;
    deep[1][2][1] = 5;
    $display("n: %0d %0d %0d %0d", n[1]["x"], n[1]["y"], n.num(), n[1].num());
    $display("deep: %0d %0d %0d", deep[1][2][1], deep[1][2][0], deep[1].num());
    q[1].push_back(6);
    q[1][0]++;
    q[2][3] = 1;
    d[1] = new[2];
    d[1][1] = 8;
    // the index is out of range in the initial value, an empty array
    d[2][1] = 8;
    $display("q: %0d %0d %0d", q[1][0], q[2].size(), q.exists(2));
    $display("d: %0d %0d %0d", d[1][1], d[2].size(), d.exists(2));
    str[1][0] = "x";
    $display("str: <%s> %0d", str[1], str.num());

    // the value of the part before the write
    f.delete();
    f[1][1] = 0;
    a[1] = 0;
    $display("same: %0d %0d", f.exists(1), a.exists(1));

    // concatenations and arguments
    {v[4][3:0], v[4][7:4]} = 8'h5a;
    set(f[2][0], f[3][1]);
    $display("args: %h %0d %0d", v[4], f[2][0], f[3][1]);
    add(f[4][3]);
    add(a[2]);
    nothing(a[3]);
    $display("ref: %0d %0d %0d", f[4][3], a[2], a.exists(3));

    // the default of the array
    def[1][0]++;
    add(def[2][1]);
    $display("default: %0d %0d %0d %0d", def[1][0], def[1][1], def[2][0],
      def[2][1]);

    // nonblocking
    i = 1;
    nb[i][3:0] <= 4'h3;
    nb[i][7:4] <= 4'h2;
    f[9][2] <= 7;
    i = 2;
    $display("before: %0d %0d", nb.num(), f.exists(9));
    #1 $display("nonblocking: %h %0d %0d", nb[1], nb.num(), f[9][2]);
  end

endmodule
