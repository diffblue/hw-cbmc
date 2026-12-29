module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators1.html

  // arithmetic
  arith_p1:  assert property (5  +  10 ===  15);
  arith_p2:  assert property (5  -  10 ===  -5);
  arith_p3:  assert property (10 -   5 ===   5);
  arith_p4:  assert property (10 *   5 ===  50);
  arith_p5:  assert property (10 /   5 ===   2);
  arith_p6:  assert property (10 /  -5 ===  -2);
  arith_p7:  assert property (10 %   3 ===   1);
  arith_p8:  assert property (+5       ===   5);
  arith_p9:  assert property (-5       ===  -5);
  arith_p10: assert property ( 2**3    ===   8);
  arith_p11: assert property (-2**3    ===  -8);

endmodule
