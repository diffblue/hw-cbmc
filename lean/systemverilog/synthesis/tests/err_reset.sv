// An if condition that is not an asynchronous control of the event list,
// and a register that is assigned on some paths of the reset branch only:
// not the template of 1364.1 5.2.2.  A reset branch that assigns nothing
// holds the value (s).
module err_reset(input logic clk, rst, a, output logic q, r, s);
  always_ff @(posedge clk or posedge rst)
    if (a) q <= 1'b0;
    else q <= a;
  always_ff @(posedge clk or posedge rst)
    if (rst) begin
      if (a) r <= 1'b0;
    end
    else r <= a;
  always_ff @(posedge clk or posedge rst)
    if (rst) begin end
    else s <= a;
endmodule
