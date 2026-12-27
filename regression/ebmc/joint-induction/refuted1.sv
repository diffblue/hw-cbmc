module main(input clk);
  reg r = 0, q = 0;

  always @(posedge clk) begin
    r <= 1;
    q <= r;
  end

  // false, refuted at timeframe 1
  F: assert property (@(posedge clk) r == 0);

  // false, refuted at timeframe 2.
  // Passes the induction base for k=1, and would pass the
  // step if F were assumed.
  G: assert property (@(posedge clk) q == 0);
endmodule
