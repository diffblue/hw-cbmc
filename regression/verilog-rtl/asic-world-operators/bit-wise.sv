module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators1.html

  // bit-wise
  bit_p1:  assert property (~4'b0001             === 4'b1110);
  bit_p2:  assert property (~4'bx001             === 4'bx110);
  bit_p3:  assert property (~4'bz001             === 4'bx110);
  bit_p4:  assert property ((4'b0001 &  4'b1001) === 4'b0001);
  bit_p5:  assert property ((4'b1001 &  4'bx001) === 4'bx001);
  bit_p6:  assert property ((4'b1001 &  4'bz001) === 4'bx001);
  bit_p7:  assert property ((4'b0001 |  4'b1001) === 4'b1001);
  bit_p8:  assert property ((4'b0001 |  4'bx001) === 4'bx001);
  bit_p9:  assert property ((4'b0001 |  4'bz001) === 4'bx001);
  bit_p10: assert property ((4'b0001 ^  4'b1001) === 4'b1000);
  bit_p11: assert property ((4'b0001 ^  4'bx001) === 4'bx000);
  bit_p12: assert property ((4'b0001 ^  4'bz001) === 4'bx000);
  bit_p13: assert property ((4'b0001 ~^ 4'b1001) === 4'b0111);
  bit_p14: assert property ((4'b0001 ~^ 4'bx001) === 4'bx111);
  bit_p15: assert property ((4'b0001 ~^ 4'bz001) === 4'bx111);

endmodule
