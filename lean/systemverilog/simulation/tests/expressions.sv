// Expressions at run time: inside with open ranges ($), real ranges and
// wildcards (11.4.13), new[] of a dynamic array with an initializer (7.5.1),
// unpacked array concatenation (10.10), array methods with with clauses
// (7.12), casts of signedness, enumerations, real to int and widths (6.24.1),
// string concatenation, replication, indexing and comparison (6.16), selects
// of a 2-state variable out of range (11.5.1).
module tb;
  typedef enum {A, B, C} e_t;
  int d [];
  int q [$];
  int u [3];
  int v;
  logic [3:0] x;
  logic signed [3:0] sx;
  real r = 2.5;
  string s;
  e_t e;
  initial begin
    v = 3;
    $display("%0d %0d", v inside {[$:2], 8}, v inside {[3:$]});
    $display("%0d %0d", r inside {[2.0:3.0]}, r inside {[1:2]});
    x = 4'b10x1;
    $display("%b %b %b", x inside {4'b1001, 4'b1011}, x inside {4'b10?1}, x inside {4'b0000});
    d = new[3];
    d = new[5](d);
    d[4] = 6;
    $display("%0d %0d %0d", d.size(), d[0], d[4]);
    d = new[2](d);
    $display("%0d %0d", d.size(), d[1]);
    q = {1, 2};
    q = {q, 3, q};
    $display("%0d %0d %0d", q.size(), q[2], q[4]);
    u = {7, 8, 9};
    q = {u, 10};
    $display("%0d %0d %0d", q.size(), q[0], q[3]);
    $display("%0d", q.sum() with (item * 2));
    $display("%0d", q.sum() with (item > 8 ? item : 0));
    q = q.find(item) with (item > 8);
    $display("%0d %0d %0d", q.size(), q[0], q[1]);
    sx = signed'(4'b1100);
    $display("%0d %0d", sx, unsigned'(sx));
    x = unsigned'(-4'sd3);
    $display("%0d", x);
    e = e_t'(2);
    $display("%s", e.name());
    v = int'(r);
    $display("%0d", v);
    v = 4'(5'h1f);
    $display("%0d", v);
    s = {"ab", "cd"};
    $display("%s %0d", s, s.len());
    s = {2{"xy"}};
    $display("%s", s);
    $display("%s", s[1]);
    $display("%0d %0d", s == "xyxy", s < "xz");
    v = 7;
    $display("%0d %0d %0d", v[1], v[3:1], v[2 +: 2]);
    $display("%b %b", x[5], v[40 -: 3]);
  end
endmodule
