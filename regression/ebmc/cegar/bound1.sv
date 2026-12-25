module top(input clk);

  reg [31:0] x, y;

  initial x = 1;
  initial y = 1;

  always @(posedge clk)
    if(x < 1000) begin
      x <= x + 1;
      y <= y + 1;
    end

  // true, but not k-inductive for small k
  p0: assert property (x <= y);

endmodule
