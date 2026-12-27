// Edge-triggered registers: asynchronous reset (1364.1 5.2.2), synchronous
// reset, clock enable, negative edge.
module ff(input logic clk, rst_n, srst, en, input logic [3:0] d,
          output logic [3:0] q1, q2, q3, q4);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n) q1 <= 4'h9;
    else if (en) q1 <= d;
  always_ff @(posedge clk)
    if (srst) q2 <= '0;
    else q2 <= q2 + 1'b1;
  always @(negedge clk) q3 <= d ^ q3;
  // an asynchronous set and reset, in priority order
  always_ff @(posedge clk or posedge srst or negedge rst_n)
    if (srst) q4 <= 4'hf;
    else if (!rst_n) q4 <= 4'h0;
    else q4 <= d;
endmodule
