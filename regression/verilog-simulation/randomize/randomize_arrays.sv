// Random arrays, their sizes (18.4, 18.5.7), foreach and unique
// constraints, array reduction (18.5.7.2), random objects (18.5.8) and
// random indices

module main;

  class leaf;
    rand bit [7:0] v;
    int id, pre;
    constraint c { v != 0; }
    function new(int id = 0); this.id = id; endfunction
    function void pre_randomize(); pre++; endfunction
  endclass

  class arrays;
    rand bit [7:0] d[];
    rand int q[$];
    rand bit [3:0] f[8];
    rand bit [7:0] m[2][3];
    rand int unsigned len;
    rand bit [7:0] aa[string];
    constraint c_len { len inside {[2:5]}; d.size() == len; }
    constraint c_d { foreach (d[i]) if (i > 0) d[i] > d[i - 1]; }
    constraint c_q { q.size inside {[1:3]}; foreach (q[i]) q[i] == i * 10; }
    constraint c_f { unique {f[0], f[1], f[2], f[3], f[4], f[5]}; f[7] == f[6] + 1; f[6] < 15; }
    constraint c_m { foreach (m[i, j]) m[i][j] inside {[i * 10 + j : i * 10 + j + 1]}; }
    constraint c_aa { foreach (aa[k]) aa[k] > 250; }
  endclass

  class sums;
    rand bit [7:0] b[6];
    rand bit [2:0] i;
    rand bit [7:0] sel;
    constraint c_sum { b.sum() with (int'(item)) == 1000; }
    constraint c_i { i < 6; b[i] == sel; sel inside {[100:110]}; }
  endclass

  class tree;
    rand leaf l, r;
    rand leaf many[3];
    leaf fixed;       // not random
    rand bit [7:0] total;
    constraint c { l.v + r.v == total; l.v > r.v; l.v < 100; }
    constraint c_many { foreach (many[i]) many[i].v == 40 + i; }
    function new();
      l = new(1); r = new(2); fixed = new(3);
      foreach (many[i]) many[i] = new(i);
    endfunction
  endclass

  class list;
    rand bit [3:0] v;
    rand list next;
    constraint c { if (next != null) next.v == v + 1; }
  endclass

  int fails;
  task check(bit ok, string what);
    if (!ok) begin fails++; $display("FAIL %s", what); end
  endtask

  arrays a;
  sums s;
  tree t;
  list n;
  int sizes[int], total;

  initial begin
    a = new;
    a.aa["x"] = 1; a.aa["y"] = 1;
    repeat (40) begin
      check(a.randomize() == 1, "arrays");
      check(a.d.size() == a.len && a.len >= 2 && a.len <= 5, "size");
      sizes[a.len]++;
      for (int i = 1; i < a.d.size(); i++) check(a.d[i] > a.d[i - 1], "ascending");
      check(a.q.size() inside {1, 2, 3}, "queue size");
      foreach (a.q[i]) check(a.q[i] == i * 10, "queue");
      for (int i = 0; i < 6; i++)
        for (int j = 0; j < i; j++) check(a.f[i] != a.f[j], "unique");
      check(a.f[7] == a.f[6] + 1 && a.f[6] < 15, "f");
      foreach (a.m[i, j]) check(a.m[i][j] - (i * 10 + j) inside {0, 1}, "m");
      check(a.aa["x"] > 250 && a.aa["y"] > 250 && a.aa.num() == 2, "associative array");
    end
    check(sizes.num() == 4, "all sizes");
    check(!(a.randomize() with { d.size() == 7; }), "no size");
    check(a.d.size() == a.len, "size kept");

    s = new;
    repeat (5) begin
      check(s.randomize() == 1, "sums");
      total = 0;
      for (int i = 0; i < 6; i++) total += s.b[i];
      check(total == 1000, "sum");
      check(s.b[s.i] == s.sel && s.sel >= 100 && s.sel <= 110, "random index");
    end

    t = new;
    t.fixed.v = 0;
    repeat (10) begin
      check(t.randomize() == 1, "tree");
      check(t.total == 8'(t.l.v + t.r.v) && t.l.v > t.r.v && t.r.v != 0, "tree values");
      for (int i = 0; i < 3; i++) check(t.many[i].v == 40 + i, "array of handles");
    end
    check(t.l.pre == 10 && t.many[2].pre == 10 && t.fixed.pre == 0 && t.fixed.v == 0, "not random");
    // the constraints of the objects apply together
    check(!(t.randomize() with { r.v == 0; }), "constraint of a member");

    n = new; n.next = new; n.next.next = new;
    check(n.randomize() == 1 && n.next.v == 5'(n.v + 1) && n.next.next.v == n.v + 2, "null guard");

    if (fails == 0) $display("ok");
  end
endmodule
