module main(input clk);
  reg r = 0, q = 0;
  reg [2:0] t = 0;

  always @(posedge clk) begin
    r <= 1;
    t <= t + 1;
    if(t == 7)
      q <= r;
  end

  // false, refuted at timeframe 1
  F: assert property (@(posedge clk) r == 0);

  // false, but only refuted at timeframe 9, which is beyond the bound
  // of the induction base. Would pass the step if F were assumed.
  G: assert property (@(posedge clk) q == 0);
endmodule
