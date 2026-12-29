module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators1.html

  // relational
  rel_p1: assert property ((5    <= 10) === 1);
  rel_p2: assert property ((5    >= 10) === 0);
  rel_p3: assert property ((1'bx <= 10) === 1'bx);
  rel_p4: assert property ((1'bz <= 10) === 1'bx);
  rel_p5: assert property ((-10  <= 10) === 1);

endmodule
