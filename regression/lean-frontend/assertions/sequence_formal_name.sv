module sub;
  real x;
endmodule

module main(input clk);

  sub s();

  int y;

  reg [1:0] c = 0;
  always @(posedge clk) c = c + 1;

  // the formals x and y are not the variables x and y
  sequence s_untyped(y);
    y ##1 !y
  endsequence

  sequence s_typed(logic [1:0] x);
    x == 1 ##1 c == 2
  endsequence

  sequence s_sequence(sequence x);
    x ##1 c == 3
  endsequence

  p0: assert property (@(posedge clk) c == 1 |-> s_untyped(c == 1));
  p1: assert property (@(posedge clk) c == 1 |-> s_typed(c));
  p2: assert property (@(posedge clk)
    c == 1 |-> s_sequence(c == 1 ##1 c == 2));

endmodule
