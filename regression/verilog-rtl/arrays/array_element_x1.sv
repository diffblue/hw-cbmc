// An x assigned to an element of an unpacked array must not
// displace the other elements (1800-2017 7.4).
module main(input clk, input [3:0] a, input [3:0] b);

  wire [3:0] w [2:0];
  assign w[2] = a;
  assign w[1] = b;
  assign w[0] = {4{1'bx}};

  reg [3:0] r [1:0];
  always @(posedge clk) begin
    r[0] <= 4'bx;
    r[1] <= a;
  end

  reg [3:0] a_old = 0;
  reg initialized = 0;
  always @(posedge clk) begin
    a_old <= a;
    initialized <= 1;
  end

  p0: assert property (w[2] == a);
  p1: assert property (w[1] == b);
  p2: assert property (initialized -> r[1] == a_old);

endmodule
