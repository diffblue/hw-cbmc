// Drivers whose bits overlap those of an earlier driver (6.5): the bits
// that the earlier driver already drives are reported, and the remaining
// bits of the later driver are synthesized (w[7:6], q[7:6], r[7:6] and
// l[3:2]), for a continuous assignment, a register, a register with an
// asynchronous reset (1364.1 5.2.2) and a latch.
module err_overlap(input logic clk, rst, en, input logic [7:0] a, b,
    output wire [7:0] w, output logic [7:0] q, r, output logic [3:0] l);
  assign w[5:0] = a[5:0];
  assign w[7:2] = b[7:2];
  always @(posedge clk) q[5:0] <= a[5:0];
  always @(posedge clk) q[7:4] <= b[7:4];
  always @(posedge clk or posedge rst)
    if (rst) r[5:0] <= 6'h15; else r[5:0] <= a[5:0];
  always @(posedge clk or posedge rst)
    if (rst) r[7:4] <= 4'h9; else r[7:4] <= b[7:4];
  always_latch if (en) l[1:0] = a[1:0];
  always_latch if (en) l[3:1] = b[3:1];
endmodule
