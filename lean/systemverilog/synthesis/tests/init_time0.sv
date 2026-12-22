// Initial values that are not constant expressions are evaluated at time 0
// (6.8, 9.2.1): with the initial values of the variables so far (in order,
// declaration initializers first), the values of constant continuous
// drivers, and the default value 0 otherwise.
module init_time0(input logic clk, input logic [3:0] a, output logic [3:0] n, m, x, w1, q, q2,
                  output logic [7:0] r);
  initial n = 0;
  initial n = n + 1;
  logic [3:0] k = 4'd2;
  initial m = k + 1;
  initial begin x = 4'd3; x[1:0] = 2'b01; end
  wire [3:0] w = 4'd5;
  initial w1 = w + 4'd1;
  initial q = 2;
  initial q2 = q + 1;
  always_ff @(posedge clk) begin q <= a; q2 <= q; end
  logic [7:0] rom [0:3];
  logic [7:0] rom2 [0:3];
  initial for (int j = 0; j < 4; j++) rom[j] = 8'(j * 3);
  initial for (int j = 0; j < 4; j++) rom2[j] = rom[j] + 8'd1;
  assign r = rom2[a[1:0]];
endmodule
