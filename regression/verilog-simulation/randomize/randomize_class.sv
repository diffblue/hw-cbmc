// randomize() of an object (1800-2023 18.3 to 18.9): the values satisfy the
// constraints, and all legal values of small ranges occur.

// the value of a division by zero does not matter if another operand
// decides (18.5.12)
class divisor;
  rand bit [2:0] a, b;
  constraint x { a % b == 1 || a < 4; (a > 5) -> (a / b == 2); }
endclass

module main;

  typedef enum bit [3:0] {A = 1, B = 4, C = 9} e_t;
  typedef struct packed { bit [3:0] hi; bit [3:0] lo; } p_t;

  class base;
    rand bit [7:0] a;
    rand int b;
    int limit = 20;
    constraint c_a { a inside {[10:12], 15}; }
    constraint c_b { b >= -2; b < limit; }
  endclass

  class derived extends base;
    rand e_t e;
    rand p_t p;
    rand bit [31:0] addr;
    rand bit [2:0] kind;
    rand logic signed [15:0] s;
    // replaces the constraint of the base class (18.5.2)
    constraint c_a { a == 77; }
    constraint c_addr { addr[1:0] == 0; addr inside {[32'h1000:32'h1fff]}; }
    constraint c_kind { if (kind < 4) p.hi == 3; else { p.hi == 5; p.lo != 0; } }
    constraint c_s { s * 3 == -21; }
  endclass

  class sum;
    rand int x, y, z;
    constraint c { x + y + z == 100; x > 0; y > 0; z > 0; x < y; y < z; }
  endclass

  class arith;
    rand bit [15:0] f, g;
    rand bit [7:0] q, r, n;
    rand bit [15:0] sh;
    constraint c1 { f * g == 32'd64507; f > 1; g > 1; }   // 251 * 257
    constraint c2 { q == 200 / n; r == 200 % n; n > 10; }
    constraint c3 { sh == 16'h1 << n[3:0]; $countones(q) == 2; }
  endclass

  class never;
    rand int x;
    constraint c { x > 5; x < 5; }
  endclass

  int fails, zeros;
  task check(bit ok, string what);
    if (!ok) begin fails++; $display("FAIL %s", what); end
  endtask

  base b;
  derived d;
  sum s;
  arith ar;
  divisor dv;
  never n;
  int seen_a[int], seen_b[int], seen_e[int];

  initial begin
    b = new;
    repeat (300) begin
      check(b.randomize() == 1, "base");
      check(b.a inside {10, 11, 12, 15}, "a");
      check(b.b >= -2 && b.b < 20, "b");
      seen_a[b.a]++;
      seen_b[b.b]++;
    end
    // each value is expected 75 times
    check(seen_a.num() == 4, "all values of a");
    foreach (seen_a[i]) ;
    check(seen_a[10] > 40 && seen_a[15] > 40, "distribution of a");
    check(seen_b.num() == 22, "all values of b");
    b.limit = -1;
    check(b.randomize() == 1 && b.b == -2, "state variable");

    d = new;
    b = d;
    repeat (60) begin
      check(b.randomize() == 1, "derived");
      check(d.a == 77, "override");
      check(d.e inside {A, B, C}, "enum");
      seen_e[d.e]++;
      check(d.addr[1:0] == 0 && d.addr >= 'h1000 && d.addr <= 'h1fff, "addr");
      check(d.kind < 4 ? d.p.hi == 3 : (d.p.hi == 5 && d.p.lo != 0), "if else");
      check(d.s == -7, "signed");
    end
    check(seen_e.num() == 3, "all enum values");

    s = new;
    repeat (20) begin
      check(s.randomize() == 1, "sum");
      check(s.x + s.y + s.z == 100 && 0 < s.x && s.x < s.y && s.y < s.z, "sum values");
    end

    ar = new;
    repeat (3) begin
      check(ar.randomize() == 1, "arith");
      check(ar.f * ar.g == 64507 && ar.f inside {251, 257}, "product");
      check(ar.n > 10 && ar.q == 200 / ar.n && ar.r == 200 % ar.n, "division");
      check(ar.sh == 1 << ar.n[3:0] && $countones(ar.q) == 2, "shift");
    end

    dv = new;
    zeros = 0;
    repeat (200) begin
      check(dv.randomize() == 1, "divisor");
      check(dv.a < 4 || (dv.b != 0 && dv.a % dv.b == 1), "remainder");
      check(dv.a <= 5 || (dv.b != 0 && dv.a / dv.b == 2), "quotient");
      if (dv.b == 0) zeros++;
      check(dv.randomize(null) == 1, "check of a divisor");
    end
    check(zeros > 0, "divisor 0");

    // without a solution, the variables keep their values (18.6.3)
    n = new;
    n.x = 42;
    check(n.randomize() == 0, "unsatisfiable");
    check(n.x == 42, "unchanged");

    if (fails == 0) $display("ok");
  end

endmodule
