// Default member values of unpacked structures (1800-2017 7.2.2):
// declarations at module, package, block, subroutine and class level.
package p;
  parameter K = 7;
  typedef struct { int a = K; logic [3:0] b; string s = "pkg"; } pt;
  pt pv;
endpackage

module sub #(parameter D = 1);
  typedef struct { int a = D + 1; bit [3:0] b; } t;
  t x;
  t arr[2];
endmodule

module main;
  parameter c = 4'h5;

  struct {
    bit [3:0] lo = c;
    bit [3:0] hi;
  } p1;

  typedef enum { RED, GREEN, BLUE } color_t;
  typedef struct { int a = 1, b, c = 3; } inner_t;
  typedef struct {
    inner_t i;                           // the defaults of inner_t
    inner_t j = '{10, 20, 30};           // overrides them
    byte arr[3] = '{1, 2, 3};
    real r = 1.5;
    string s = "hi";
    color_t e = BLUE;
    byte w = 300;                        // truncated, as in an assignment
    int q[$] = '{4, 5};
  } outer_t;

  // explicit initializers override the defaults
  outer_t o;
  inner_t init = '{7, 8, 9};
  inner_t init_default = '{default: 4};
  inner_t copy = p1_copy();
  inner_t grid[2][2];
  p::pt pv;

  sub #(5) s5();
  sub s1();

  function automatic inner_t p1_copy();
    // the result variable is a variable of the type
    p1_copy.b = 2;
  endfunction

  function automatic int count(int n);
    inner_t l;
    l.a += n;
    return l.a;
  endfunction

  function int constant_function(int n);
    inner_t l;
    return l.a + l.c + n;
  endfunction
  localparam CF = constant_function(100);

  task automatic t1(output inner_t y);
    y.b = 5;
  endtask

  class C;
    inner_t m;
    static inner_t sm;
    struct { int z = c * 2; } anon;
  endclass

  class G #(int N = 3);
    typedef struct { int n = N; logic [3:0] x = 4'b1x0z; } nt;
    nt v;
  endclass

  C obj;
  G #(8) g8;
  G g3;
  inner_t out;

  initial begin
    p1.hi = 4'ha;
    $display("p1 %h %h", p1.hi, p1.lo);
    $display("o %p", o);
    $display("init %p %p", init, init_default);
    $display("copy %p", copy);
    $display("grid %p", grid);
    $display("package %p %p", p::pv, pv);
    $display("instances %0d %0d %0d %0d", s5.x.a, s5.arr[1].a, s1.x.a, s1.arr[0].a);
    // automatic variables have the defaults on each entry
    $display("count %0d %0d", count(10), count(20));
    $display("constant function %0d", CF);
    for (int k = 0; k < 2; k++) begin
      automatic inner_t b;
      $display("block %p", b);
      b.a = 99;
    end
    begin : named
      static inner_t s;
      $display("static %p", s);
    end
    out.a = 50;
    t1(out);
    $display("output %p", out);
    obj = new; g8 = new; g3 = new;
    $display("class %p %p %0d", obj.m, C::sm, obj.anon.z);
    $display("specialization %0d %0d %b", g8.v.n, g3.v.n, g3.v.x);
  end
endmodule
