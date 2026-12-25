module top(input clk, input [7:0] in);

  // a -> b -> c is the cone of the property
  reg [7:0] a, b, c;

  // unrelated to the property
  reg [31:0] big1, big2;

  initial begin
    a = 0; b = 0; c = 0;
    big1 = 0; big2 = 0;
  end

  always @(posedge clk) begin
    a <= a & in;
    b <= a;
    c <= b;
    big1 <= big1 * in + 3;
    big2 <= big2 ^ big1;
  end

  p0: assert property (c == 0);

endmodule
