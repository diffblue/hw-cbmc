module main(input clk, input a);

  reg x;

  initial x = 0;

  always @(posedge clk)
    if(a) x <= 1;

  assume property (always s_eventually a);

  // expected to pass, owing to the fairness assumption
  p0: assert property (s_eventually always x);

endmodule
