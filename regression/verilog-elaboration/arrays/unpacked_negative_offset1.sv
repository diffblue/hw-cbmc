module main(input clk, input signed [1:0] a, input [7:0] d);

  // The indices of both arrays are -2, -1, 0, 1, which are the values
  // of the 2-bit signed index a.
  reg [7:0] t [-2:1];  // ascending
  reg [7:0] u [1:-2];  // descending

  always @(posedge clk) begin
    t[a] <= d;
    u[a] <= d;
  end

  // the previous write, and the previous values of the elements with
  // index 0
  reg valid;
  reg signed [1:0] last_a;
  reg [7:0] last_d, last_t0, last_u0;

  initial valid = 0;

  always @(posedge clk) begin
    valid <= 1;
    last_a <= a;
    last_d <= d;
    last_t0 <= t[0];
    last_u0 <= u[0];
  end

  // the element that was written holds the value written
  p0: assert property (valid -> t[last_a] == last_d);
  p1: assert property (valid -> u[last_a] == last_d);

  // a write to another element keeps the element with index 0
  p2: assert property (valid && last_a != 0 -> t[0] == last_t0);
  p3: assert property (valid && last_a != 0 -> u[0] == last_u0);

  // fail: a write to another element is not visible at index 0
  n0: assert property (valid && last_a == -2 -> t[0] == last_d);
  n1: assert property (valid && last_a == -2 -> u[0] == last_d);

endmodule
