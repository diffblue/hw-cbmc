module top(input clk);
  reg b0, b1, b2;
  initial begin b0 = 0; b1 = 0; b2 = 0; end
  always @(posedge clk) begin
    b0 <= !b0;
    b1 <= b1 ^ b0;
    b2 <= b2 ^ (b1 & b0);
  end
  // 111 is reached after 7 steps
  assert property (!(b0 && b1 && b2));
endmodule
