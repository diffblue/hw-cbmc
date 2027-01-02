module main(input clk, input [7:0] data);

  typedef int my_type;
  my_type x;

  // constant strings
  p0: assert final ($typename(x) == "int");
  p1: assert final ($typename(x) != "byte");
  p2: assert final ($typename(x) == "byte");

  // the string comparison is an operand
  p3: assert final ($typename(x) == "byte" || data == data);
  p4: assert final ($typename(x) == "int" && data != 5);

  // in a concurrent assertion
  p5: assert property (@(posedge clk) $typename(x) == "int" |-> data != 5);

endmodule
