// An automatic variable declared inside a procedural block with an
// initializer. Per IEEE 1800-2017 6.21 and 10.5, the initializer is
// evaluated each time the block is entered, i.e., it is a blocking
// assignment at the declaration point and not an initial value.
// Hence y == a always holds.
module top(input wire a, output reg y);

  always @* begin
    automatic reg temporary = a;
    y = temporary;
  end

  p: assert property (y == a);

endmodule
