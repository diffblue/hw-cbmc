// Simulator behaviour found with the Icarus Verilog test suite.
`timescale 1ns/100ps
module child(output reg o = 1'b1, output reg [3:0] q);
  initial q = 4'd5;
endmodule
module top;
  reg a = 1, b, hidden;
  wire w1, w2, o;
  wire [3:0] q;
  wire [7:0] v1, v2;
  real r;
  integer seed, k, y;
  reg [3:0] t;
  // a delayed driver is x before its first update (6.6)
  assign #5 w1 = a;
  and #5 (w2, a, a);
  // x and z bits are 0 in a conversion to real (6.12.2)
  assign v1[3:0] = 4'd2;
  assign v2 = v1 + 0.0;
  // a variable output port with an initializer (23.2.2.1)
  child c(o, q);
  function f(input i);
    f = i | hidden;
  endfunction
  function [3:0] g(input [3:0] x);
    g = x + 1;
  endfunction
  wire [3:0] ga = g(t);
  // always_comb is sensitive to what the functions it calls read (9.2.2.2.1)
  always_comb y = f(b);
  // an old-style port redeclared with a data type (13.3, 13.4)
  function real half;
    input x;
    real x;
    half = x / 2;
  endfunction
  task tk;
    begin t = 1; #3 t = 2; end
  endtask
  initial begin
    $timeformat(-9, 2, " ns", 10);
    $printtimescale;
    #0.25 $display("t=%t %0t $time=%0d $realtime=%f", $realtime, 1.5, $time, $realtime);
    $display("%b %b %b %b %b %b", w1, w2, v1, v2, o, q);
    #5 $display("%b %b %b", w1, w2, v2);
    seed = 0;
    $display("%h %h %h", $random(seed), $random(seed), seed);
    $display("%h", $random);
    r = 1234567890.0;
    $display("%g %G %e %.3f %10.2e %g %g", r, r, r, 3.14159, 0.000123456, 1.0e-5, 100.0);
    $display("%0.2f", half(3.0));
    b = 0; hidden = 0;
    #1 $display("y=%0d", y);
    hidden = 1;
    #1 $display("y=%0d", y);
    // disable of a task (9.6.2)
    fork
      tk;
      #1 disable tk;
    join
    $display("t=%0d ga=%0d at %0t", t, ga, $realtime);
    // $monitor with empty arguments (21.2.1.1)
    $monitor($time,, t);
    #1 t = 7;
    #1 $finish;
  end
endmodule
