module sub;
  int x;
  real y;
endmodule

module main(input clk);

  sub s();

  reg [1:0] c = 0;
  always @(posedge clk) c = c + 1;

  // the formals x and y are not the variables of the other module
  property p_untyped(x);
    x |=> !x
  endproperty

  property p_typed(logic [1:0] x, bit y);
    x == 1 |-> y
  endproperty

  property p_property(property x);
    c == 1 |-> x
  endproperty

  p0: assert property (@(posedge clk) p_untyped(c == 1));
  p1: assert property (@(posedge clk) p_typed(c, c != 0));
  p2: assert property (@(posedge clk) p_property(c == 1));

endmodule
