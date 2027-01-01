// randomize() with (18.7), local:: (18.7.1), argument lists (18.11),
// randomize(null) (18.11.1), std::randomize (18.12), rand_mode (18.8),
// constraint_mode (18.9), pre_randomize and post_randomize (18.6.2)

package p;
  class item;
    rand bit [7:0] a, b;
    bit [7:0] c = 3;
    static rand bit [3:0] st;
    localparam int K = 6;
    typedef enum {LOW, HIGH} level_t;
    rand level_t lv;
    int pre, post;
    constraint c_a { a < 100; }
    constraint c_b { b > a; }
    function int twice(int v); return 2 * v; endfunction
    function void pre_randomize(); pre++; endfunction
    function void post_randomize(); post++; endfunction
  endclass

  class sub extends item;
    function void pre_randomize(); super.pre_randomize(); pre += 10; endfunction
    function bit go(int a);
      // `a` is the property, `local::a` the argument
      return this.randomize() with { a == local::a; b == a + 1; };
    endfunction
    function bit go2(item other);
      return other.randomize() with { a == local::a; b == local::this.b; };
    endfunction
  endclass
endpackage

module main;
  import p::*;

  int fails;
  task check(bit ok, string what);
    if (!ok) begin fails++; $display("FAIL %s", what); end
  endtask

  item it;
  sub su;
  int a, x, y, lim;
  bit [3:0] nib;
  bit [7:0] arr[4];

  function automatic bit locals(output int r);
    int lo = 5, v;
    locals = std::randomize(v) with { v inside {[lo:lo + 2]}; };
    r = v;
  endfunction

  initial begin
    it = new;
    a = 50;
    lim = 90;
    check(it.randomize() with { a == 7; b < lim; lv == HIGH; } == 1, "with");
    check(it.a == 7 && it.b > 7 && it.b < 90 && it.lv == item::HIGH, "with values");
    check(it.randomize() with { a == local::a; } && it.a == 50, "local::");
    check(it.randomize() with { a == K; b == twice(c) + 4; } && it.a == 6 && it.b == 10, "constant and method");
    // only `b` is looked up in the class
    check(it.randomize() with (b) { b == a + 1; } && it.b == 51, "restricted");
    check(!(it.randomize() with { a > 200; }), "contradiction");
    check(it.randomize() with { st == 9; } && item::st == 9, "static");

    // argument lists: the other variables are state variables
    it.a = 20; it.b = 21; it.c = 0;
    check(it.randomize(c) with { c == b + 1; } == 1, "argument list");
    check(it.a == 20 && it.b == 21 && it.c == 22, "argument list values");
    check(it.randomize(null) == 1, "null, constraints hold");
    it.b = 5;
    check(it.randomize(null) == 0 && it.a == 20 && it.b == 5, "null, constraints do not hold");
    check(it.randomize(b) == 1 && it.a == 20 && it.b > 20, "repair b");

    // modes
    it.a.rand_mode(0);
    check(it.a.rand_mode() == 0 && it.b.rand_mode() == 1, "rand_mode query");
    it.a = 254;
    check(it.randomize() == 0, "a is a state variable");
    it.c_a.constraint_mode(0);
    check(it.c_a.constraint_mode() == 0 && it.c_b.constraint_mode() == 1, "constraint_mode query");
    check(it.randomize() == 1 && it.a == 254 && it.b == 255, "constraint off");
    it.constraint_mode(0);
    check(it.randomize() with { b == 1; } == 1 && it.b == 1, "all constraints off");
    it.constraint_mode(1);
    it.rand_mode(1);
    check(it.a.rand_mode() == 1 && it.randomize() == 1 && it.a < 100, "all on");
    it.rand_mode(0);
    x = it.a;
    check(it.randomize() == 1 && it.a == x, "all variables off");

    // pre_randomize is called for a failing call, post_randomize is not
    su = new;
    check(su.randomize() == 1 && su.pre == 11 && su.post == 1, "pre and post");
    check(!(su.randomize() with { a == 99; b == 3; }) && su.pre == 22 && su.post == 1, "no post");
    check(su.go(33) == 1 && su.a == 33 && su.b == 34, "local argument");
    it.rand_mode(1);
    check(su.go2(it) == 1 && it.a == 33 && it.b == 34, "local::this");

    // scope randomize
    repeat (20) begin
      check(std::randomize(x, y) with { x > 10; x < 20; y == x * x; } == 1, "std");
      check(x > 10 && x < 20 && y == x * x, "std values");
    end
    check(randomize(nib) with { nib[3:2] == 2'b10; nib[0]; } && nib inside {9, 11}, "without std");
    check(locals(x) && x inside {5, 6, 7}, "locals");
    check(std::randomize(arr) with { foreach (arr[i]) arr[i] == i * 3; } == 1, "array");
    foreach (arr[i]) check(arr[i] == i * 3, "array values");
    check(!std::randomize(x) with { x < 0; x > 0; }, "std fails");
    x = 1; y = 1;
    check(std::randomize() with { x == y; } == 1, "std as a checker");
    void'(std::randomize(x));

    if (fails == 0) $display("ok");
  end
endmodule
