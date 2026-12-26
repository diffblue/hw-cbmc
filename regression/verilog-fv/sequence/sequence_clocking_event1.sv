module main(input clk);

  reg [7:0] x = 0;
  always @(posedge clk) x <= x + 1;

  // 1800-2017 16.7: a sequence may begin with a clocking event
  sequence seq;
    @(posedge clk) x == 0 ##1 x == 1;
  endsequence

  sequence seq_bad;
    @(posedge clk) x == 0 ##1 x == 2;
  endsequence

  initial p1: assert property (seq);
  initial p2: assert property (seq_bad);

endmodule
