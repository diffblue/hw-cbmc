// Array methods (7.9, 7.12), with and without parentheses (13.5.5) and
// with `with` clauses.
module top;
  int q[$] = '{5, 3, 8, 1, 3};
  int r[$];
  int a[string];
  int b[int];
  string s;
  int k, n;
  initial begin
    $display("size %0d", q.size);
    r = q.find with (item > 2);
    $display("find %p", r);
    r = q.find_index with (item == 3);
    $display("find_index %p", r);
    r = q.find_first(x) with (x < 4);
    $display("find_first %p", r);
    r = q.find_last_index with (item == 3);
    $display("find_last_index %p", r);
    r = q.min;
    $display("min %p", r);
    r = q.max();
    $display("max %p", r);
    r = q.unique;
    $display("unique %p", r);
    r = q.unique_index;
    $display("unique_index %p", r);
    $display("sum %0d", q.sum);
    $display("sum with %0d", q.sum with (item * 2));
    $display("and %0d xor %0d or %0d", q.and, q.xor(), q.or);
    $display("idx %0d", q.sum with (item.index));
    q.sort;
    $display("sort %p", q);
    q.rsort();
    $display("rsort %p", q);
    q.reverse;
    $display("reverse %p", q);
    q.sort with (-item);
    $display("sort desc %p", q);
    a["b"] = 2; a["a"] = 1; a["c"] = 3;
    if (a.first(s)) $display("first %s", s);
    while (a.next(s)) $display("next %s", s);
    if (a.last(s)) $display("last %s", s);
    if (a.prev(s)) $display("prev %s", s);
    $display("num %0d", a.num);
    b[-1] = 4; b[5] = 6; b[2] = 9;
    if (b.first(k)) do $display("key %0d = %0d", k, b[k]); while (b.next(k));
    r = b.find_index with (item > 5);
    $display("b find_index %p", r);
    n = q.pop_back;
    $display("pop %0d %p", n, q);
  end
endmodule
