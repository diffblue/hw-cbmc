module main(input [7:0] i, input [1:0] d, input c);

  // The operands of | are extended to the size of the larger one
  // (1800-2017 11.6.1), and the result is a vector.
  p0: assert final (i[d | c] == i[d | {1'b0, c}]);
  p1: assert final (i[d | c] == i[d]);

endmodule
