// randc (1800-2023 18.4.2), dist (18.5.3), soft (18.5.13), solve ... before (18.5.9),
// implications (18.5.5), and the generators of objects (18.13, 18.14).
// The bounds on the counts are more than six standard deviations wide.

module main;

  class cyc;
    randc bit [2:0] c;
    randc bit [1:0] d;
    constraint c_d { d != 2; }
  endclass

  class dst;
    rand bit [7:0] x;
    rand int y;
    rand bit sel;
    rand bit [3:0] z;
    constraint c_x { x dist {10 := 1, [20:22] := 1, 100 :/ 4, 200 := 0}; }
    constraint c_y { y dist {[0:99] :/ 1, [1000:1999] :/ 1}; }
    constraint c_z { sel -> z dist {1 := 9, 2 := 1}; !sel -> z == 5; }
  endclass

  class sft;
    rand int a, b;
    constraint c1 { soft a == 1; soft a == 2; soft b == 7; }
  endclass

  class sft2 extends sft;
    constraint c2 { soft a == 3; }
  endclass

  class ord;
    rand bit s;
    rand bit [7:0] d;
    constraint c { s -> d == 0; }
  endclass

  class ord2 extends ord;
    constraint o { solve s before d; }
  endclass

  int fails;
  task check(bit ok, string what);
    if (!ok) begin fails++; $display("FAIL %s", what); end
  endtask

  cyc c;
  dst d;
  sft s;
  sft2 s2;
  ord o;
  ord2 o2;
  int cnt[int];
  bit [7:0] seen;
  bit [3:0] seen_d;
  int n1, n2, lows;
  string st;
  int v[4];

  initial begin
    c = new;
    repeat (5) begin
      // each cycle has all values once
      seen = 0;
      repeat (8) begin
        check(c.randomize() == 1, "randc");
        check(!seen[c.c] && c.d != 2, "repeated value");
        seen[c.c] = 1;
      end
      check(seen == 8'hff, "cycle");
    end

    d = new;
    repeat (800) begin
      check(d.randomize() == 1, "dist");
      cnt[d.x]++;
      if (d.y < 100) lows++;
      check(d.y inside {[0:99], [1000:1999]}, "y");
      if (d.sel) begin n1 += d.z == 1; n2 += d.z == 2; end
      check(d.sel ? d.z inside {1, 2} : d.z == 5, "z");
    end
    check(cnt.num() == 5 && !cnt.exists(200), "dist values");
    // expected: 100 for 10, 20, 21, 22 and 400 for 100
    check(cnt[10] > 40 && cnt[10] < 160 && cnt[21] > 40 && cnt[21] < 160, "weight :=");
    check(cnt[100] > 310 && cnt[100] < 490, "weight :/");
    check(lows > 310 && lows < 490, "weights of ranges");
    check(n1 > 5 * n2, "conditional distribution");
    // a distribution does not make the constraints fail
    check(d.randomize() with { x == 22; } && d.x == 22, "dist and ==");
    check(!(d.randomize() with { x == 200; }), "weight 0");
    check(!(d.randomize() with { x == 23; }), "not in the distribution");

    s = new;
    check(s.randomize() == 1 && s.a == 2 && s.b == 7, "the last soft constraint");
    check(s.randomize() with { a == 1; } && s.a == 1 && s.b == 7, "soft and hard");
    check(s.randomize() with { soft a == 9; } && s.a == 9, "soft inline");
    check(s.randomize() with { disable soft a; a inside {[50:60]}; } && s.a >= 50 && s.b == 7, "disable soft");
    s2 = new;
    check(s2.randomize() == 1 && s2.a == 3, "soft in a derived class");
    check(s2.randomize() with { a != 3; } && s2.a == 2, "next soft constraint");

    // of the 257 solutions of `ord`, one has s = 1
    o = new; o2 = new;
    n1 = 0; n2 = 0;
    repeat (400) begin
      check(o.randomize() && o2.randomize(), "order");
      check((!o.s || o.d == 0) && (!o2.s || o2.d == 0), "implication");
      n1 += o.s; n2 += o2.s;
    end
    check(n1 < 14, "uniform solutions");
    check(n2 > 130 && n2 < 270, "solve before");

    // the same seed gives the same values
    d.srandom(17);
    st = d.get_randstate();
    foreach (v[i]) begin void'(d.randomize()); v[i] = d.y; end
    d.set_randstate(st);
    foreach (v[i]) begin void'(d.randomize()); check(v[i] == d.y, "set_randstate"); end
    d.srandom(17);
    void'(d.randomize());
    check(v[0] == d.y, "srandom");
    // a new object is seeded by the process (18.14.2)
    $srandom(5); d = new; void'(d.randomize()); n1 = d.y;
    $srandom(5); d = new; void'(d.randomize());
    check(n1 == d.y, "seed of a new object");

    if (fails == 0) $display("ok");
  end
endmodule
