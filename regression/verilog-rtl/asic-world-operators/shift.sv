module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators2.html

  // logical left shift
  shift_p1: assert property (4'b1001 << 1 === 4'b0010);
  shift_p2: assert property (4'b10x1 << 1 === 4'b0x10);
  shift_p3: assert property (4'b10z1 << 1 === 4'b0z10);
  // right shift
  shift_p4: assert property (4'b1001 >> 1 === 4'b0100);
  shift_p5: assert property (4'b10x1 >> 1 === 4'b010x);
  shift_p6: assert property (4'b10z1 >> 1 === 4'b010z);

endmodule
