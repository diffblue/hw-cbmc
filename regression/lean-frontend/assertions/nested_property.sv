// nested instances of a property that is not recursive
module main(input logic clk, a);

  property p(y);
    y and (1 |=> y)
  endproperty

  p0: assert property (@(posedge clk) p(p(p(a))));

endmodule
