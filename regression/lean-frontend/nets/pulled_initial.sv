// The values that initial procedures read (at time 0) include the pull
// values of tri0/tri1 nets (1800-2017 6.6.5), also through output ports
// that are nets and that the instance does not drive or drives partly.
module undriven(output [1:0] o, output reg [1:0] q);
  initial q = o;
endmodule
module partial(output [1:0] o, output reg [1:0] q);
  assign o[0] = 0;
  initial q = o;
endmodule
module mid(output [1:0] o, output reg [1:0] q);
  undriven c(o, q);
endmodule
module pulled(output tri1 [1:0] o, output reg [1:0] q);
  initial q = o;
endmodule
module main;
  tri1 [1:0] t1; reg [1:0] r1; initial r1 = t1;
  p1: assert final (r1 == 3 && t1 == 3);
  tri0 [1:0] t0; reg [1:0] r0; initial r0 = t0;
  p2: assert final (r0 == 0 && t0 == 0);
  tri1 [1:0] t2; assign t2[1] = 0; reg [1:0] r2; initial r2 = t2;
  p3: assert final (r2 == 1);
  tri1 [1:0] t3; wire [1:0] q3; reg [1:0] r3; partial c3(t3, q3); initial r3 = t3;
  p4: assert final (r3 == 2 && q3 == 2);
  tri1 [1:0] t4; wire [1:0] q4; mid c4(t4, q4);
  p5: assert final (q4 == 3);
  wire [1:0] t5; wire [1:0] q5; reg [1:0] r5; pulled c5(t5, q5); initial r5 = t5;
  p6: assert final (r5 == 3 && q5 == 3 && t5 == 3);
  // the port is pulled, but its net has a driver
  wire [1:0] t6; wire [1:0] q6; assign t6 = 1; pulled c6(t6, q6);
  p7: assert final (q6 == 1);
  tri1 [2:0] t7; wire [1:0] q7; undriven c7(t7[2:1], q7);
  p8: assert final (q7 == 3);
endmodule
