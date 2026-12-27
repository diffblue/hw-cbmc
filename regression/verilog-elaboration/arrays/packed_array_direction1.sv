module main(input clk, input [7:0] b, input c);

  // A packed array is assigned as a vector.  The leftmost element of the
  // right-hand side is assigned to the leftmost element of the left-hand
  // side, irrespective of the direction of the ranges (1800-2017 7.4.1,
  // 10.7).
  logic [1:4][1:0] ascending;
  logic [4:1][1:0] v_cont, v_block, v_if, v_concat;

  assign ascending = b;
  assign v_cont = ascending;

  always_comb v_block = ascending;

  always_comb
    if(c) v_if = ascending; else v_if = b;

  // the concatenation is a vector
  assign v_concat = {ascending};

  p0: assert property (@(posedge clk) v_cont == b);
  p1: assert property (@(posedge clk) v_cont[4] == b[7:6]);
  p2: assert property (@(posedge clk) v_block == b);
  p3: assert property (@(posedge clk) v_if == b);
  p4: assert property (@(posedge clk) v_concat == b);

  // the elements are not matched by index
  r0: assert property (@(posedge clk) v_cont[1] == b[7:6]);
  r1: assert property (@(posedge clk) v_block[1] == b[7:6]);
  r2: assert property (@(posedge clk) v_concat[1] == b[7:6]);

endmodule
