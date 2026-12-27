// Constant function calls (13.4.3): the functions are interpreted at
// elaboration time.  Each `chk` array has size 1 if its condition holds,
// and an illegal size -1 otherwise.
package cf_pkg;
  localparam int Base = 3;
  function automatic int idx_width(int unsigned n);
    return (n > 1) ? $clog2(n) : 1;
  endfunction
  // a package function that uses a package parameter
  function automatic int plus_base(int x);
    return x + Base;
  endfunction
  localparam int InPkg = plus_base(4);
endpackage

module const_function #(parameter int N = 8) ();
  import cf_pkg::idx_width;
  `define CHECK(n, c) bit n [(c) ? 1 : -1];

  // the Verilog-2001 idiom: the result variable and a loop
  function integer clog2;
    input integer value;
    begin
      value = value - 1;
      for (clog2 = 0; value > 0; clog2 = clog2 + 1)
        value = value >> 1;
    end
  endfunction
  localparam L = clog2(N);
  reg [L-1:0] r;
  `CHECK(c1, $bits(r) == 3 && clog2(1) == 0 && clog2(1025) == 11)

  // recursion of an automatic function (13.4.2)
  function automatic int fact(int n);
    if (n <= 1) return 1;
    return n * fact(n - 1);
  endfunction
  `CHECK(c2, fact(5) == 120 && fact(12) == 479001600)

  // a call before the declaration, and a call of another function
  `CHECK(c3, gcd(48, 18) == 6 && lcm(4, 6) == 12)
  function automatic int gcd(int a, int b);
    while (b != 0) begin
      int t;
      t = b;
      b = a % b;
      a = t;
    end
    return a;
  endfunction
  function automatic int lcm(int a, int b);
    return a / gcd(a, b) * b;
  endfunction

  // the bit lengths of 11.6 inside the function: a 4-bit variable wraps
  function automatic logic [3:0] wrap(logic [3:0] x);
    x += 1;
    return x;
  endfunction
  `CHECK(c4, wrap(4'hF) == 4'h0 && wrap(4'h3) == 4'h4)

  // case, casez and case inside; do-while, repeat, break and continue
  function automatic int classify(logic [3:0] x);
    casez (x)
      4'b1???: return 3;
      4'b01??: return 2;
      default: ;
    endcase
    case (x) inside
      [4'd2:4'd3]: return 1;
      default: return 0;
    endcase
  endfunction
  `CHECK(c5, classify(4'b1010) == 3 && classify(4'b0110) == 2 && classify(3) == 1 && classify(1) == 0)
  function automatic int loops(int n);
    int s = 0;
    int i = 0;
    do i++; while (i < n);
    repeat (3) s += i;
    for (int k = 0; k < 100; k++) begin
      if (k == n) break;
      if (k % 2 == 0) continue;
      s += k;
    end
    return s;
  endfunction
  `CHECK(c6, loops(5) == 15 + 1 + 3)

  // local arrays and structures, foreach, bit- and part-select writes
  typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
  function automatic int sum_tab(int n);
    int tab [4];
    pair_t p;
    logic [7:0] v;
    int s;
    foreach (tab[i]) tab[i] = i * n;
    s = 0;
    foreach (tab[i]) s += tab[i];
    p.hi = 4'hA;
    p.lo = 4'h5;
    v = 8'h00;
    v[7:4] = 4'hC;
    v[0] = 1'b1;
    return s + p + v;
  endfunction
  `CHECK(c7, sum_tab(2) == 12 + 8'hA5 + 8'hC1)

  // default and named arguments (13.5.3, 13.5.4)
  function automatic int dflt(int a, int b = 10);
    return a * b;
  endfunction
  `CHECK(c8, dflt(2) == 20 && dflt(.b(3), .a(2)) == 6)

  // package functions, imported or by name, and package parameters
  `CHECK(c9, idx_width(1) == 1 && idx_width(17) == 5 && cf_pkg::plus_base(1) == 4)
  `CHECK(c10, cf_pkg::InPkg == 7)

  // parameter values, ranges, replication counts, generate conditions
  localparam int W = idx_width(N * 4);
  logic [W-1:0] w;
  localparam logic [3:0] Rep = {fact(2){2'b01}};
  `CHECK(c11, $bits(w) == 5 && Rep == 4'b0101)
  if (gcd(N, 12) == 4) begin : g_true
    logic [fact(3)-1:0] x;
  end
  `CHECK(c12, $bits(g_true.x) == 6)

  // a function called without parentheses (13.5.5)
  function automatic int seven;
    return 7;
  endfunction
  `CHECK(c13, seven == 7)

  // system functions of constant expressions in a constant function
  function automatic int bits_of(logic [11:0] x);
    return $bits(x) + $countones(x) + $clog2(x);
  endfunction
  `CHECK(c14, bits_of(12'd5) == 12 + 2 + 3)
endmodule
