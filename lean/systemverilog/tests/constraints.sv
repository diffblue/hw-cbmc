// Constraint blocks and inline constraints (18.5, 18.7, 18.12): every
// form of constraint item, class member and local scopes, `local::`.
package p;
  typedef enum {A, B, C} e_t;
endpackage

class Base;
  rand int unsigned x;
  rand bit [7:0] arr[];
  rand bit [3:0] m2[4][3];
  randc bit [3:0] rc;
  rand p::e_t kind;
  int limit = 10;
  real lo = 0.5;
  rand real r;
  static int count;
  function int twice(int v); return 2 * v; endfunction
  constraint c_basic { x inside {[1:limit], 100, [200:$]}; x != 5; }
  constraint c_dist { x dist {1 := 10, [2:5] :/ 20, default :/ 1}; }
  constraint c_real { r dist {[0.0:1.0] :/ 1, 2.5 := 2}; r > lo; }
  constraint c_impl { (kind == p::A) -> { x < 10; x > 0; }
                      kind == p::B -> x == 20;
                      x > 0 -> {arr.size(), x} != 0; }
  constraint c_if { if (x > 10) arr.size() < 4; else if (x == 0) { arr.size() == 0; } else arr.size() inside {[1:3]}; }
  constraint c_foreach { foreach (arr[i]) { arr[i] > i; if (i > 0) arr[i] != arr[i-1]; }
                         foreach (m2[i, j]) m2[i][j] < j + i;
                         foreach (m2[, j]) j < 3; }
  constraint c_unique { unique {arr}; unique {m2[0][1], m2[1][2]}; }
  constraint c_soft { soft x == 3; soft x dist {3, 4}; soft x > 0 -> x < 1000; disable soft x; disable soft arr.size; }
  constraint c_solve { solve kind before x; solve arr.size() before x; }
  constraint c_func { x == twice(limit) || x < arr.sum() with (int'(item)); }
  constraint c_rc { rc inside {[1:15]}; rc != 3; }
  static constraint c_static { x < 1000000; }
  constraint c_proto;
  extern constraint c_ext;
  constraint c_empty { }
  constraint c_this { this.x < 2 ** 20; x <-> x; }
endclass

constraint Base::c_proto { x > 0; }
constraint Base::c_ext { kind != p::C; }

class Node;
  rand int n;
  rand Node next;
  constraint sort { next != null -> n < next.n; }
endclass

class Derived extends Base;
  rand bit [7:0] y;
  constraint c_derived { y > x[7:0]; super.x > 0; }
endclass

module top;
  Base b;
  int local_v, success;
  int a, bb;
  task automatic t(Base o, int x);
    success = o.randomize() with { x < local::x; arr.size() == local_v; };
    success = o.randomize() with (x) { x < local_v; };
    success = o.randomize(x) with { x > 1; };
    success = std::randomize(a, bb) with { a < bb; a + bb < 10; solve a before bb; };
    success = randomize(a) with { a inside {[0:3]}; };
  endtask
  initial begin
    b = new;
    success = b.randomize() with { x == 4; soft kind == p::A; };
    if (b.randomize() with { foreach (arr[i]) arr[i] == i; }) $display("ok");
  end
endmodule
