// Array query functions (20.7) of scalars, enums and strings, also as the
// elements of arrays, in simulation and in constant expressions.
module array_query2;
  typedef enum logic [0:2] { A, B } e_t;
  typedef enum logic { C, D } se_t;
  typedef struct { int a; } us_t;
  logic s;
  se_t se;
  logic sa [0:3];
  e_t [3:1] ea [2];
  e_t eq [$];
  us_t ua [4:1];
  real r;
  string str = "abc", str0 = "";
  string stra [2:0];
  int as [string];
  int d [];
  integer x;

  localparam int DS = $dimensions(s), DSE = $dimensions(se);
  localparam integer LS = $left(s), LSE = $size(se);
  localparam int DEA = $dimensions(ea), LEA3 = $left(ea, 3), REA3 = $right(ea, 3);
  localparam int DUA = $dimensions(ua), DSTR = $dimensions(stra);
  localparam integer SSTR2 = $size(stra, 2), SUA2 = $size(ua, 2);
  localparam string P = "hello";
  localparam int PS = $size(P), PR = $right(P), PI = $increment(P);
  localparam integer PX = $left(ea, 'x);

  // foreach in a constant function uses the same dimensions
  function automatic int count(string t);
    count = 0;
    foreach (t[i]) if (t[i] == "l") count += i;
  endfunction
  localparam int CNT = count(P);

  function automatic int sum(logic [0:2] e);
    sum = 0;
    foreach (e[i]) if (e[i]) sum = 10 * sum + i + 1;
  endfunction
  localparam int SUM = sum(3'b101);

  initial begin
    // no dimensions
    $display("s: %0d %0d %0d %0d", $dimensions(s), $left(s), $size(s), $increment(s));
    $display("se: %0d %0d", $dimensions(se), $size(se));
    $display("r: %0d %0d", $dimensions(r), $increment(r));
    $display("const s: %0d %0d %0d %0d", DS, DSE, LS, LSE);
    // elements without dimensions
    $display("sa: %0d %0d %0d %0d", $dimensions(sa), $size(sa), $size(sa, 2), $dimensions(sa[0]));
    $display("ua: %0d %0d %0d %0d", $dimensions(ua), $left(ua), $size(ua, 2), $dimensions(ua[1]));
    $display("stra: %0d %0d %0d %0d", $dimensions(stra), $size(stra), $size(stra, 2), $dimensions(stra[0]));
    $display("const: %0d %0d %0d %0d", DUA, SUA2, DSTR, SSTR2);
    // the range of the base type of an enum
    $display("ea: %0d %0d", $dimensions(ea), $unpacked_dimensions(ea));
    for (int k = 0; k <= 4; k++)
      $display("ea,%0d: %0d %0d %0d %0d", k, $left(ea, k), $right(ea, k), $increment(ea, k), $size(ea, k));
    $display("const ea: %0d %0d %0d %0d", DEA, LEA3, REA3, PX);
    $display("eq: %0d %0d %0d %0d %0d", $dimensions(eq), $right(eq), $increment(eq), $left(eq, 2), $right(eq, 2));
    // strings
    $display("str: %0d %0d %0d %0d %0d %0d", $left(str), $right(str), $low(str), $high(str),
             $increment(str), $size(str));
    $display("str0: %0d %0d %0d %0d %0d", $left(str0), $right(str0), $increment(str0), $size(str0), $size(str0, 2));
    $display("const str: %0d %0d %0d", PS, PR, PI);
    $display("foreach: %0d %0d", CNT, SUM);
    // empty arrays; an index type that is not integral
    $display("d: %0d %0d %0d", $right(d), $increment(d), $size(d));
    as["a"] = 1;
    $display("as: %0d %0d %0d", $dimensions(as), $left(as), $high(as));
    // an x dimension
    $display("x: %0d %0d", $left(ea, x), $size(eq, x));
  end
endmodule
