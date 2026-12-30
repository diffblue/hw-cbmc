// The conditional operator with an ambiguous (x) condition on strings,
// class handles, dynamic arrays, queues and associative arrays (1800-2017
// 11.4.11): the result is either operand if they are equal.  Otherwise,
// arrays of the same size are combined element by element, arrays of
// different sizes give an empty array, and the result for the other types is
// the default value (Table 7-1).
module main;

  class C;
    int v;
  endclass

  C c1, c2, c3;
  string a = "ab", b = "cd", s;
  int d1[], d2[], d3[], d4[];
  int q1[$] = '{1, 2}, q2[$] = '{1, 3}, q3[$];
  int as1[string], as2[string], as3[string];
  logic c = 1'bx;

  initial begin
    s = c ? a : b;
    $display("strings: <%s>", s);
    s = c ? a : "ab";
    $display("equal strings: <%s>", s);

    c1 = new;
    c2 = new;
    c3 = c ? c1 : c2;
    $display("handles: null %b", c3 == null);
    c3 = c ? c1 : c1;
    $display("equal handles: same %b", c3 == c1);

    d1 = new[2];
    d2 = new[3];
    d4 = new[2];
    d1[0] = 7;
    d4[0] = 7;
    d4[1] = 9;
    d3 = c ? d1 : d2;
    $display("different sizes: %0d", d3.size());
    d3 = c ? d1 : d4;
    $display("dynamic arrays: %0d %0d %0d", d3.size(), d3[0], d3[1]);
    q3 = c ? q1 : q2;
    $display("queues: %0d %0d %0d", q3.size(), q3[0], q3[1]);

    as1["a"] = 1;
    as2["a"] = 2;
    as3 = c ? as1 : as2;
    $display("associative arrays: %0d", as3.num());
    as3 = c ? as1 : as1;
    $display("equal associative arrays: %0d", as3.num());
  end

endmodule
