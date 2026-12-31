// Array query functions (20.7) for any number of packed and unpacked
// dimensions, through type definitions, on types and on expressions, in
// simulation and in constant expressions (localparams).
module array_query;
  // dimensions 1, 2 (unpacked), 3 (packed)
  logic [5:2] p [7:0][0:2];
  // dimensions 1 (unpacked), 2, 3 (packed of the typedef), 4, 5 (packed)
  typedef logic [3:0][1:0] pk_t;
  typedef pk_t [0:2] pk3_t;
  pk3_t ta [5];
  // 20.7: "Dimension numbers 3 4 1 2"
  typedef logic [1:2][1:3] w_t;
  w_t m [4:1][2:0];
  int iv;
  byte bv [1:0];
  int d [];
  int q [$];
  int aa [int];
  byte ab [byte unsigned];
  int dq [] [3];
  string s = "hello";
  typedef struct { int a; } us_t;
  us_t us;
  real r;

  localparam int PD = $dimensions(p);
  localparam int PU = $unpacked_dimensions(p);
  localparam int PL2 = $left(p, 2);
  localparam int PH3 = $high(p, 3);
  localparam int TD = $dimensions(pk3_t);
  localparam int TS4 = $size(ta, 4);
  localparam int TI2 = $increment(ta, 2);
  localparam int ML1 = $left(m, 1), ML2 = $left(m, 2), ML3 = $left(m, 3), ML4 = $left(m, 4);

  initial begin
    $display("p: %0d %0d", $dimensions(p), $unpacked_dimensions(p));
    for (int k = 1; k <= 3; k++)
      $display("p,%0d: %0d %0d %0d %0d %0d %0d", k, $left(p, k), $right(p, k),
               $low(p, k), $high(p, k), $increment(p, k), $size(p, k));
    $display("p,4: %0d %0d", $left(p, 4), $size(p, 0));
    $display("p[1]: %0d %0d %0d", $dimensions(p[1]), $left(p[1]), $size(p[1][0]));
    $display("const p: %0d %0d %0d %0d", PD, PU, PL2, PH3);
    $display("ta: %0d %0d", $dimensions(ta), $unpacked_dimensions(ta));
    for (int k = 1; k <= 5; k++)
      $display("ta,%0d: %0d %0d %0d %0d", k, $left(ta, k), $right(ta, k), $increment(ta, k), $size(ta, k));
    $display("pk3_t: %0d %0d %0d %0d", $dimensions(pk3_t), $left(pk3_t, 1), $size(pk3_t, 3), $bits(pk3_t));
    $display("const ta: %0d %0d %0d", TD, TS4, TI2);
    $display("m: %0d %0d %0d %0d", $left(m, 1), $left(m, 2), $left(m, 3), $left(m, 4));
    $display("const m: %0d %0d %0d %0d", ML1, ML2, ML3, ML4);
    $display("int: %0d %0d %0d %0d", $dimensions(iv), $left(iv), $right(iv), $size(int));
    $display("byte: %0d %0d %0d", $dimensions(bv), $left(bv, 2), $size(bv, 1));
    d = new[3]; q = '{4, 5};
    $display("d: %0d %0d %0d %0d %0d %0d %0d", $dimensions(d), $left(d), $right(d),
             $low(d), $high(d), $increment(d), $size(d));
    $display("q: %0d %0d %0d %0d", $right(q), $increment(q), $size(q), $left(q, 2));
    q.delete();
    $display("empty q: %0d %0d %0d %0d %0d", $left(q), $right(q), $low(q), $high(q), $size(q));
    $display("aa empty: %0d %0d %0d %0d", $size(aa), $left(aa), $low(aa), $high(aa));
    aa[7] = 1; aa[-3] = 2; aa[12] = 3;
    $display("aa: %0d %0d %0d %0d %0d %0d", $left(aa), $right(aa), $low(aa), $high(aa),
             $increment(aa), $size(aa));
    ab[200] = 1;
    $display("ab: %0d %0d %0d", $right(ab), $low(ab), $high(ab));
    dq = new[2];
    $display("dq: %0d %0d %0d %0d", $dimensions(dq), $unpacked_dimensions(dq), $size(dq), $size(dq, 3));
    $display("string: %0d %0d", $dimensions(s), $unpacked_dimensions(s));
    $display("other: %0d %0d %0d", $dimensions(us), $dimensions(r), $unpacked_dimensions(iv));
    // 'x where $dimensions is 0
    $display("other: %0d %0d", $left(us), $size(r));
  end
endmodule
