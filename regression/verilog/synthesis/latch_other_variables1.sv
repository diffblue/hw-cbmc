// A block with an explicit sensitivity list runs again when a variable in
// the list changes, also when the block itself writes it. The block is
// combinational: q reads the value of t that the block has just written,
// not the value of t from the previous state.
module main(input clk, input s, input a, input b);
  reg t, q;
  always @(s or a or b or t)
    case(s)
      1'b0: begin t <= a; q <= t; end
      1'b1: begin t <= b; q <= t; end
    endcase
  p0: assert property (@(posedge clk) q == (s ? b : a));
  n0: assert property (@(posedge clk) ##1 q == $past(t));
endmodule
