module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators2.html

  // conditional
  cond_p1: assert property ((1'b0 ? 2'b11 : 1'b0) === 2'b00);
  cond_p2: assert property ((1'b1 ? 2'b11 : 1'b0) === 2'b11);
  cond_p3: assert property ((1'bz ? 2'b11 : 1'b0) === 2'bxx);
  cond_p4: assert property ((1'bx ? 2'b11 : 1'b0) === 2'bxx);
  cond_p5: assert property ((1'b1 ? 2'b11 : 1'bz) === 2'b11);
  cond_p6: assert property ((1'b1 ? 2'b11 : 1'bx) === 2'b11);
  cond_p7: assert property ((1'b0 ? 2'b11 : 1'bz) === 2'b0z);
  cond_p8: assert property ((1'b0 ? 2'b11 : 1'bx) === 2'b0x);

endmodule
