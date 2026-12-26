module main(input clk, input [3:0] i);

  // declaration initializer
  bit [3:0] a = 5;

  // an initial statement is not a declaration initializer
  bit [3:0] c;
  initial c = 5;

  always @(posedge clk) begin
    a <= i;
    c <= i;
  end

  // 1800-2017 16.5.1: the default sampled value of a static variable
  // is the value assigned in its declaration, or, in the absence of
  // such an assignment, the default value of its type.  $past returns
  // the default sampled value when there is no prior clock tick
  // (16.9.3).
  initial p0: assert property ($past(a) == 5);
  initial p1: assert property ($past(c) == 0);

endmodule
