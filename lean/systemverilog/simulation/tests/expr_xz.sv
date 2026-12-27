// Values of expressions with x and z bits, reals and selects, at run
// time (continuous assignments) and in constant expressions (parameter
// overrides, evaluated by the elaborator).  Found by differential testing.
module show #(parameter integer K = 0, parameter [39:0] P = 0);
  initial $display("const %0d %b", K, P);
endmodule

module top;
  reg [3:0] a = 4'b1z01;
  reg signed [7:0] s = -128;
  reg c = 0;
  reg cx = 1'bx;
  bit [7:0] b = 8'b10110011;
  integer i = 1'bx;
  wire [39:0] w0 = 'hx;           // 5.7.1: x-extended to 40 bits
  wire [39:0] w1 = 'bz1;          // z-extended
  wire [39:0] w2 = 'h1x;          // top bit 0: zero-extended
  wire [3:0] w3 = +a;             // 11.4.3: unary plus is arithmetic
  wire [7:0] w4 = b[i];           // 11.5.1: invalid select of a 2-state vector is 0
  wire [7:0] w5 = b[9 -: 4];
  real r0, r1, r2, r3;
  reg [69:0] big;
  localparam bit [7:0] B = 8'b10110011;
  show #(0, 'hx) s0();
  show #(1, 'bz1) s1();
  show #(2, +4'b1z01) s2();
  show #(3, B[1'bx]) s3();
  show #(4, B[9 -: 4]) s4();
  show #(5, $rtoi(0 ? 1.5 : 8'sb10000000)) s5();
  show #(6, $rtoi(0.5 * 4'b1x01)) s6();
  show #(7, 36893488147420151808.0) s7();  // 2**65 + 2**20
  initial begin
    #1;
    $display("%b %b %b", w0, w1, w2);
    $display("%b %b %b", w3, w4, w5);
    r0 = c ? 1.5 : s;             // 11.8.2: the integral branch is converted with its sign
    r1 = cx ? 1.5 : 1.5;          // 11.4.11: equal values
    r2 = cx ? 1.5 : 2.5;          // otherwise the default value 0.0 (Table 7-1)
    r3 = 0.5 * 4'b1x01;           // 6.12.1: x and z bits are 0 in a conversion to real
    $display("%f %f %f %f", r0, r1, r2, r3);
    big = 36893488147419103232.0; // 2**65 (6.12.1: conversion without saturation)
    $display("%h", big);
    big = -18446744073709551616.0;
    $display("%h", big);
  end
endmodule
