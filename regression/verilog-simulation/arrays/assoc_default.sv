// Associative array literals with a default (1800-2017 7.9.11): the value
// of the entries that do not exist (7.8.6), which are not allocated.

module main;

  typedef enum { RED, GREEN } color_t;
  typedef struct { int x; int y; } pair_t;
  typedef struct { int m[int]; } wrap_t;
  typedef int map_t[int];

  string words[int] = '{default: "hello"};
  int a[int] = '{1: 10, 5: 50, default: 7};
  int s[string] = '{"one": 1, "two": 2, default: -1};
  int w[*] = '{3: 33, default: 9};
  int e[color_t] = '{RED: 1, default: 2};
  logic [3:0] ones[int] = '{default: '1};
  logic [15:0] wide[int];
  logic [7:0] big = 200;
  pair_t p[int] = '{default: '{1, 2}};
  int q[int][$] = '{default: '{2, 3}};
  int n[string][int] = '{"a": '{1: 11, default: 12}, default: '{default: 5}};
  wrap_t st = '{m: '{4: 44, default: 8}};
  map_t b, c;
  localparam map_t LP = '{2: 22, default: 21};
  int k;

  function automatic int by_value(int m[int]);
    m[100] = 1;
    return m[100] + m[999];
  endfunction

  function automatic map_t result();
    return '{default: 77};
  endfunction

  initial begin
    // reads do not allocate entries
    $display("words: %s %0d", words[1], words.num());
    words[1] = "world";
    $display("words: %s %s %0d", words[0], words[1], words.num());

    // indices and default; the methods are not affected by the default
    $display("a: %0d %0d %0d", a[1], a[5], a[2]);
    $display("a: %0d %0d %0d %0d", a.num(), a.size(), a.exists(2), a.exists(5));
    void'(a.first(k));
    $display("a: first %0d, next %0d %0d, end %0d", k, a.next(k), k, a.next(k));

    // index types
    $display("s: %0d %0d %0d", s["one"], s["three"], s.num());
    $display("w: %0d %0d %0d", w[3], w[4], w.num());
    $display("e: %0d %0d %0d", e[RED], e[GREEN], e.num());

    // the value is evaluated as in an assignment to an element
    wide = '{default: big + big};
    $display("context: %b %0d", ones[0], wide[0]);

    // nested element types
    $display("p: %0d %0d %0d", p[3].x, p[3].y, p.num());
    $display("q: %0d %0d %0d", q[3].size(), q[3][1], q.num());
    $display("n: %0d %0d %0d %0d", n["a"][1], n["a"][2], n["b"][1], n.num());
    $display("st: %0d %0d", st.m[4], st.m[5]);
    $display("LP: %0d %0d", LP[2], LP[3]);

    // delete removes entries only
    a.delete(1);
    $display("delete: %0d %0d", a[1], a.num());
    a.delete();
    $display("delete: %0d %0d", a[5], a.num());

    // an entry with the value of the default is an entry
    a[3] = 7;
    $display("same value: %0d %0d", a.num(), a.exists(3));

    // the default is copied with the array
    $display("no default: %0d", b[8]);
    b = a;
    b[4] = 40;
    $display("copy: %0d %0d %0d, %0d", b[3], b[4], b[8], a.num());
    $display("argument: %0d, %0d", by_value(a), a.num());
    b = result();
    $display("result: %0d %0d", b[3], b.num());

    // the default is not an entry: == compares the entries
    b = '{1: 1, 2: 2, default: 3};
    c = '{2: 2, 1: 1, default: 4};
    $display("==: %0d %0d", b == c, b != c);
    c[9] = 9;
    $display("==: %0d %0d", b == c, b != c);

    // a literal that differs only in the default is a new value
    b = '{default: 5};
    b = '{default: 6};
    $display("replaced: %0d", b[1]);
    // a literal without default
    b = '{1: 1};
    $display("removed: %0d %0d", b[1], b[2]);

    // reads and writes of an entry that does not exist start with the
    // default (7.8.7)
    a = '{default: 7};
    a[1]++;
    a[2] += 10;
    a[3]--;
    $display("7.8.7: %0d %0d %0d %0d %0d", a[1], a[2], a[3], a[4], a.num());
    p[4].x = 5;
    ones[1][0] = 0;
    q[1].push_back(4);
    n["c"][2]++;
    $display("7.8.7: %0d %0d %0d", p[4].x, p[4].y, p.num());
    $display("7.8.7: %b %b %0d", ones[1], ones[2], ones.num());
    $display("7.8.7: %0d %0d", q[1].size(), q[2].size());
    $display("7.8.7: %0d %0d %0d", n["c"][2], n["c"][3], n["c"].num());
  end

endmodule
