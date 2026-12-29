module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators1.html

  // equality
  equal_p1:  assert property ((4'bx001 ===  4'bx001) == 1);
  equal_p2:  assert property ((4'bx0x1 ===  4'bx001) == 0);
  equal_p3:  assert property ((4'bz0x1 ===  4'bz0x1) == 1);
  equal_p4:  assert property ((4'bz0x1 ===  4'bz001) == 0);
  equal_p5:  assert property ((4'bx0x1 !==  4'bx001) == 1);
  equal_p6:  assert property ((4'bz0x1 !==  4'bz001) == 1);
  equal_p7:  assert property ((5       ==   10     ) == 0);
  equal_p8:  assert property ((5       ==    5     ) == 1);
  equal_p9:  assert property ((5       !=    5     ) == 0);
  equal_p10: assert property ((5       !=    6     ) == 1);

endmodule
