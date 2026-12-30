// The lifetimes of the variables of subroutines (6.21, 13.3.1, 13.4.1,
// 13.4.2).
// Expected:
// - loops(), the example top_legal of 6.21 in a static function: loop3 is
//   automatic, initialized at each entry of its block: 1 2 1 2 in each
//   call; loop2 is static, initialized once at time 0: 1 2 3 4 in the
//   first call, 5 6 7 8 in the second;
// - ta, an automatic task: s is declared static (1, then 2), a is
//   automatic (1 at each call): r = 10 * s + a = 11, then 21;
// - fa, an automatic function: s starts at 100 (101, then 102), a at 1
//   (2 at each call): 1012, then 1022;
// - g: `return` assigns the result variable (13.4.1), which keeps its
//   value: g = 1, returns 5 (g = 5); g = 6, returns 10; g = 11, returns 15;
// - next, called by a continuous assignment at time 0 (y = 1) and then
//   by the initial procedure (2): one variable k for both;
// - each generate block has its own function gc and variable gc.gc: two
//   calls give 2 in both blocks.
module static_lifetime;
  function void loops();
    for (int i = 0; i < 2; i++) begin
      automatic int loop3 = 0;
      for (int j = 0; j < 2; j++) begin loop3++; $write(" %0d", loop3); end
    end
    $write(" |");
    for (int i = 0; i < 2; i++) begin
      static int loop2 = 0;
      for (int j = 0; j < 2; j++) begin loop2++; $write(" %0d", loop2); end
    end
    $display("");
  endfunction
  task automatic ta(output int r);
    static int s;
    int a;
    s++;
    a++;
    r = 10 * s + a;
  endtask
  function automatic int fa();
    static int s = 100;
    int a = 1;
    s++;
    a++;
    return 10 * s + a;
  endfunction
  function bit [3:0] g();
    g = g + 4'd1;
    return g + 4'd4;
  endfunction
  function bit [3:0] next(); static bit [3:0] k; k++; return k; endfunction
  bit [3:0] y;
  assign y = next();
  for (genvar i = 0; i < 2; i++) begin : gen
    function int gc(); gc++; endfunction
    initial #(2 + i) begin
      void'(gc());
      $display("gen[%0d].gc=%0d", i, gc());
    end
  end
  initial begin
    int r;
    loops();
    loops();
    ta(r);
    $display("ta=%0d", r);
    ta(r);
    $display("ta=%0d", r);
    $display("fa=%0d", fa());
    $display("fa=%0d", fa());
    $display("g=%0d", g());
    $display("g=%0d", g());
    $display("g=%0d", g());
    #1 $display("y=%0d next.k=%0d", y, next.k);
    $display("next=%0d", next());
  end
endmodule
