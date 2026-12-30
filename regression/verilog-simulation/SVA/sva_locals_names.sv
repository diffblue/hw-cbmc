// Names of local variables and `local input` formals do not capture names
// in the actual arguments or in the bodies of nested instances (F.4.1).
module top;
  logic clk = 0, a = 1, b = 0;
  logic [7:0] d = 7, x = 1;
  always #5 clk = ~clk;

  // the `x` of the caller, not that of `s1`
  sequence s1(v);
    int x;
    (1, x = 1) ##0 (v == x);
  endsequence
  property q1;
    int x;
    (1, x = d) |-> s1(x);  // 7 == 1
  endproperty
  a1: assert property (@(posedge clk) q1) else $display("a1 fails (expected)");

  // the signal `a`, not the first formal
  sequence s2(local input logic a, local input logic x);
    !a && x;
  endsequence
  a2: assert property (@(posedge clk) s2(b, a)) else $display("FAIL a2");

  // `d` in the body of `s3` is the signal, not the variable of `q3`
  sequence s3(v);
    v == d;
  endsequence
  property q3;
    int d;
    (1, d = 3) |-> s3(7);
  endproperty
  a3: assert property (@(posedge clk) q3) else $display("FAIL a3");

  // a formal with the name of a signal of another type
  sequence s4(logic [7:0] a);
    a == 7;
  endsequence
  a4: assert property (@(posedge clk) s4(d)) else $display("FAIL a4");

  // the initial value of `y` reads the variable declared before it
  property q5(local input int x);
    int y = x + 1;
    y == 8;
  endproperty
  a5: assert property (@(posedge clk) q5(d)) else $display("FAIL a5");

  initial #8 $finish;
endmodule
