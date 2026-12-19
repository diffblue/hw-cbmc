// Static and automatic lifetimes (6.21, 13.3, 13.4.2): variables of
// static subroutines and blocks keep their values between calls and
// entries, with storage per instance; automatic ones are fresh.
package p;
  // package subroutines are static by default
  function int acc(int d);
    int c;
    if (d == 0) c = 0;
    c = c + d;
    return c;
  endfunction
endpackage

package automatic pa;
  function int acc(int d);
    int c;
    c = c + d;
    return c;
  endfunction
endpackage

module m(input logic clk, input int id);
  function int cnt();
    integer n;
    if (n === 'x) n = 0;
    n = n + 1;
    return n;
  endfunction
  always @(posedge clk) begin : counter
    integer k;
    if (k === 'x) k = 0;
    k = k + 1;
    $display("%0d: k=%0d cnt=%0d", id, k, cnt());
  end
endmodule

// all subroutines and blocks of an automatic module are automatic
module automatic am;
  function int fact(int n);
    int c;
    c = n;
    if (n > 1) c = n * fact(n - 1);
    return c;
  endfunction
  initial $display("am fact(5) = %0d", fact(5));
endmodule

module top;
  logic clk = 0;
  m a(clk, 1);
  m b(clk, 2);
  am x();

  // A03: a static initializer runs once; c2 keeps its value
  function integer cnt(input integer d);
    static integer c = 0;
    c = c + d;
    return c;
  endfunction
  function integer cnt2(input integer d);
    integer c2;
    if (d == 0) c2 = 100;
    c2 = c2 + 1;
    return c2;
  endfunction

  // the formals and the result variable of a static function are static
  function integer last(input integer d);
    if (d < 0) return last;
    last = d;
  endfunction

  // a static variable in an automatic function
  function automatic int fact(int n);
    static int calls = 0;
    calls++;
    if (n <= 1) return 1;
    return n * fact(n - 1);
  endfunction

  // a static task: its variable and its formal are shared
  task tk(input int d, output int o);
    int s;
    s = s + d;
    o = s;
  endtask

  integer r1, r2, r3;
  int t;
  initial begin
    r1 = cnt(1); r2 = cnt(1); r3 = cnt(1);
    $display("%0d %0d %0d", r1, r2, r3);
    r1 = cnt2(0); r2 = cnt2(1); r3 = cnt2(1);
    $display("%0d %0d %0d", r1, r2, r3);
    r1 = last(7); r2 = last(-1);
    $display("last %0d %0d", r1, r2);
    $display("fact(5) = %0d after %0d calls", fact(5), fact.calls);
    tk(2, t); tk(3, t);
    $display("tk %0d, d = %0d, s = %0d", t, tk.d, top.tk.s);
    $display("p::acc %0d %0d %0d", p::acc(0), p::acc(2), p::acc(3));
    $display("pa::acc %0d %0d %0d", pa::acc(1), pa::acc(2), pa::acc(3));
    // the example of 6.21
    for (int i = 0; i < 3; i++) begin
      automatic int loop3 = 0;
      for (int j = 0; j < 3; j++) begin
        loop3++;
        $write("%0d ", loop3);
      end
    end
    $display("");
    for (int i = 0; i < 3; i++) begin
      static int loop2 = 0;
      for (int j = 0; j < 3; j++) begin
        loop2++;
        $write("%0d ", loop2);
      end
    end
    $display("");
    #1 clk = 1; #1 clk = 0; #1 clk = 1;
    #1 $display("%0d %0d", a.counter.k, top.b.counter.k);
  end
endmodule
