module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators1.html

  // logical
  logic_p1:  assert property ((1'b1 && 1'b1) === 'b1);
  logic_p2:  assert property ((1'b1 && 1'b0) === 'b0);
  logic_p3:  assert property ((1'b1 && 1'bx) === 'bx);
  logic_p4:  assert property ((1'b1 || 1'b0) === 'b1);
  logic_p5:  assert property ((1'b0 || 1'b0) === 'b0);
  logic_p6:  assert property ((1'b0 || 1'bx) === 'bx);
  logic_p7:  assert property ((! 1'b1      ) === 'b0);
  logic_p8:  assert property ((! 1'b0      ) === 'b1);
  logic_p9:  assert property ((!2'b10      ) === 'b0);
  logic_p10: assert property ((! 1'bx      ) === 'bx);
  logic_p11: assert property ((! 1'bz      ) === 'bx);

endmodule
