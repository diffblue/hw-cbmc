// Constant function calls (13.4.3) are evaluated at elaboration time: they
// have no effect on the values of the variables at simulation time, nor
// on other constant function calls; their variables are initialized as
// for the simulation.  Every call in a constant expression (also a call
// in a constant function) starts with the initial values of the static
// variables of the function.  The run time starts with the initial
// values too (6.21: the initializer is executed once, at time 0).
// Expected:
// - Q1 = Q2 = fc() = 1 (c starts at 0) and R1 = R2 = fi() = 6 (i starts
//   at its initializer 5);
// - Q3 = twice() = fc() + fc() = 1 + 1 = 2;
// - u1.P = fc() = 1 (a parameter value assignment), u1.L = fs() = 1;
//   L of each instance is 1;
// - LB, a local parameter of a block, = fc() = 1;
// - at run time fc() gives 1, then 2, and fi() 6, then 7;
// - in each instance, the run-time calls of fs start from 0: 1, then 2.
module static_const_sub #(parameter int P = 0);
  function int fs(); static int s; s++; return s; endfunction
  localparam int L = fs();
  initial #1 $display("%m P=%0d L=%0d fs=%0d", P, L, fs());
  initial #2 $display("%m fs=%0d", fs());
endmodule

module static_const;
  function int fc(); static int c; c++; return c; endfunction
  function int fi(); static int i = 5; i++; return i; endfunction
  function int twice(); return fc() + fc(); endfunction
  localparam int Q1 = fc(), Q2 = fc(), R1 = fi(), R2 = fi(), Q3 = twice();
  static_const_sub #(.P(fc())) u1();
  static_const_sub u2();
  initial begin
    $display("Q1=%0d Q2=%0d R1=%0d R2=%0d Q3=%0d", Q1, Q2, R1, R2, Q3);
    begin
      localparam int LB = fc();
      $display("LB=%0d", LB);
    end
    $display("fc=%0d", fc());
    $display("fc=%0d", fc());
    $display("fi=%0d", fi());
    $display("fi=%0d", fi());
  end
endmodule
