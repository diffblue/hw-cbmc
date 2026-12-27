module main(input clk);

  // a parameter with x and z bits
  localparam logic [3:0] P = 4'bx0z1;

  p0: assert property (@(posedge clk) P === 4'bx0z1);

  // fails
  p1: assert property (@(posedge clk) 0);

endmodule
