// an event control takes a sequence, not a property (9.4.2.4)
module m(input logic clk, a, b);
  property p;
    @(posedge clk) a |-> b;
  endproperty
  initial @p $display("p");
endmodule
