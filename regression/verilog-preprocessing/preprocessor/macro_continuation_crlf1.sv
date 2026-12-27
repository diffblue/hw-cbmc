`define ADD_ONE(x) ((x) + \
  1)
`define ADD_TWO(x) ((x) + // continue \
  2)

module main;
  initial $display("%0d %0d", `ADD_ONE(3), `ADD_TWO(3));
endmodule
