// Unpacked array concatenation (10.10), queue slices with `$` (7.10.1),
// streaming concatenation (11.4.14), array methods without parentheses
// (13.5.5), locator, ordering, reduction and traversal methods with and
// without `with` clauses (7.9, 7.12).
module top;
  int s[] = {10, 20, 2, 11, 5};
  int q[$];
  int a3[1:3];
  byte ba[2];
  string sa[2];
  string hello = "hello";
  int j, k, n;
  byte bq[$];
  bit [95:0] y;
  int aa[string];
  string key;
  int ai[int];
  typedef struct { int x; int y; } pt_t;
  pt_t pts[$];
  initial begin
    q = {1, 2, 3};
    q = {q[0:1], 10, q[2:$]};
    q = {};
    a3 = {1, 2, 3};
    ba = {4'h6, 4'hf};
    sa = {hello, " world"};
    q = {q, s};
    j = {<< byte {32'h01020304}};
    bq = {<< byte {j}};
    y = {>> {j, j, j}};
    {>> {j}} = 32'hdeadbeef;
    y = {<< 4 {j}};
    y = {<< int {q with [0+:2]}};
    n = q.size + q[$] + s.size;
    q = q.find with (item > 2);
    q = q.find_index(x) with (x == 3 && x.index > 0);
    q = s.find_first with (item < 4);
    q = s.unique_index;
    q = s.min;
    j = s.sum with (item * 2);
    j = s.and + s.or + s.xor() + s.product;
    j = s.sum with (item.index);
    s.sort;
    s.rsort();
    s.reverse;
    s.shuffle;
    s.sort with (-item);
    pts.sort with (item.y);
    q = pts.find_index with (item.x > item.y);
    aa["a"] = 1;
    if (aa.first(key)) while (aa.next(key)) j++;
    if (aa.last(key)) j = aa.prev(key);
    j = aa.num + aa.size;
    ai[-1] = 4;
    if (ai.first(k)) do j += ai[k]; while (ai.next(k));
    q = ai.find_index with (item > 3);
    k = q.pop_back;
    q.delete;
  end
endmodule
