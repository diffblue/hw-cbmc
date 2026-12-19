// Built-in methods: string methods (6.16: len, toupper, tolower, substr
// including an out-of-range end, getc out of range, compare, icompare, atoi,
// putc, itoa), enumeration methods (6.19.5: first, last, next and prev with
// a count, wrapping around, name, num), queue methods (7.10.2: push_front,
// push_back, insert, pop_front, pop_back, delete of an element and of all),
// reduction methods (7.12.3), associative array methods (7.8: num, exists,
// first, next, last, prev, delete) with string and signed int indices
// (ordered numerically as signed values, 7.8.4).
module tb;
  typedef enum logic [2:0] {RED = 1, GREEN = 2, BLUE = 4, WHITE = 6} color_t;
  color_t c;
  string s, t;
  int q[$];
  int aa[string];
  int ai[int];
  string k;
  int n, r;
  initial begin
    s = "Hello World";
    $display("%0d %s %s", s.len(), s.toupper(), s.tolower());
    $display("[%s] [%s] [%s]", s.substr(0, 4), s.substr(6, 10), s.substr(6, 11));
    $display("%0d %0d", s.getc(4), s.getc(20));
    t = "hello world";
    $display("%0d %0d %0d", s.compare(t) < 0, t.compare(s) > 0, s.icompare(t));
    $display("%0d", s.compare(s));
    t = "  123";
    $display("%0d", t.atoi());
    s.putc(0, "J");
    $display("%s", s);
    t.itoa(-45);
    $display("%s %0d", t, t.len());
    c = c.first();
    $display("%s %0d %0d", c.name(), c, c.num());
    c = c.next();
    $display("%s", c.name());
    c = c.next(2);
    $display("%s", c.name());
    c = c.next();
    $display("%s", c.name());
    c = c.prev();
    $display("%s", c.name());
    c = c.prev(3);
    $display("%s", c.name());
    c = c.last();
    $display("%s %0d", c.name(), c);
    q = '{5, 1, 4};
    q.push_front(9);
    q.push_back(7);
    q.insert(2, 8);
    n = q.size();
    foreach (q[j]) $write("%0d ", q[j]);
    $display("size %0d", n);
    $display("%0d %0d", q.pop_front(), q.pop_back());
    q.delete(1);
    foreach (q[j]) $write("%0d ", q[j]);
    $display("");
    $display("%0d %0d %0d %0d %0d", q.sum(), q.product(), q.and(), q.or(), q.xor());
    q.delete();
    $display("%0d", q.size());
    aa["b"] = 2; aa["a"] = 1; aa["c"] = 3;
    $display("%0d %0d %0d", aa.num(), aa.exists("a"), aa.exists("z"));
    if (aa.first(k)) $display("first %s", k);
    if (aa.next(k)) $display("next %s", k);
    if (aa.last(k)) $display("last %s", k);
    if (aa.prev(k)) $display("prev %s", k);
    k = "a";
    $display("%0d", aa.prev(k));
    aa.delete("b");
    $display("%0d", aa.num());
    aa.delete();
    $display("%0d", aa.num());
    ai[10] = 1; ai[-3] = 2; ai[7] = 3;
    if (ai.first(n)) $display("%0d", n);
    if (ai.next(n)) $display("%0d", n);
    if (ai.last(n)) $display("%0d", n);
  end
endmodule
