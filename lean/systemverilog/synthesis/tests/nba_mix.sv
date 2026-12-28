// Blocking and nonblocking assignments to one variable in a procedure: the
// nonblocking ones take effect last, also those that precede a blocking one
// (4.9.3); the reads see the blocking ones only.
module nba_mix(input logic clk, rst, c, input logic [7:0] d,
               output logic [7:0] x, y, z, r);
  always_ff @(posedge clk) begin
    x <= d;
    x = 8'd2;
    r = x;
  end
  always_ff @(posedge clk) begin
    y[7:4] = d[3:0];
    if (c) y[5:2] <= 4'hf;
    y[3:0] = d[7:4];
  end
  // the asynchronous reset with the other kind of assignment
  always_ff @(posedge clk or posedge rst)
    if (rst) z <= 8'd5;
    else z = d;
endmodule
