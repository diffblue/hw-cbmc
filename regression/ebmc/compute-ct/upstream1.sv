module top(input clk, input [7:0] in);
  // a stays 0, and hence, so do b and c, which read a and b.
  // Counting all states would give 2^24-1; the SCC of each bit of
  // b reads a, restricted to the values reachable for a.
  reg [7:0] a, b, c;
  initial begin a = 0; b = 0; c = 0; end
  always @(posedge clk) begin
    a <= a & in;
    b <= a;
    c <= b;
  end
  assert property (c == 0);
endmodule
