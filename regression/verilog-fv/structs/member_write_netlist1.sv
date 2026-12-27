module main(input clk, input [1:0] a, input [2:0] d);

  // An unpacked struct with an unpacked array and a vector as members,
  // both written with a variable index.
  struct {
    logic [2:0] m [0:3];
    logic [3:0] x;
  } s;

  always @(posedge clk) begin
    s.m[a] <= d;
    s.x[a] <= d[0];
  end

  // the previous write
  reg valid;
  reg [1:0] last_a;
  reg [2:0] last_d;

  initial valid = 0;

  always @(posedge clk) begin
    valid <= 1;
    last_a <= a;
    last_d <= d;
  end

  p0: assert property (valid -> s.m[last_a] == last_d);
  p1: assert property (valid -> s.x[last_a] == last_d[0]);

endmodule
