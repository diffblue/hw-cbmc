module main(input[31:0] in1, in2, in3);

  // follows
  // http://www.asic-world.com/verilog/operators2.html

  // reduction
  redu_p1:  assert property ( & 4'b1001 === 'b0);
  redu_p2:  assert property ( & 4'bx111 === 'bx);
  redu_p3:  assert property ( & 4'bz111 === 'bx);
  redu_p4:  assert property (~& 4'b1001 === 'b1);
  redu_p5:  assert property (~& 4'bx001 === 'b1);
  redu_p6:  assert property (~& 4'bz001 === 'b1);
  redu_p7:  assert property ( | 4'b1001 === 'b1);
  redu_p8:  assert property ( | 4'bx000 === 'bx);
  redu_p9:  assert property ( | 4'bz000 === 'bx);
  redu_p10: assert property (~| 4'b1001 === 'b0);
  redu_p11: assert property (~| 4'bx001 === 'b0);
  redu_p12: assert property (~| 4'bz001 === 'b0);
  redu_p13: assert property ( ^ 4'b1001 === 'b0);
  redu_p14: assert property ( ^ 4'bx001 === 'bx);
  redu_p15: assert property ( ^ 4'bz001 === 'bx);
  redu_p16: assert property (~^ 4'b1001 === 'b1);
  redu_p17: assert property (~^ 4'bx001 === 'bx);
  redu_p18: assert property (~^ 4'bz001 === 'bx);

endmodule
