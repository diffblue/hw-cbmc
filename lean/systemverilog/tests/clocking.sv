// Clocking blocks (14.3), default clocking (14.12), global clocking and
// the global clocking sampled value functions (14.14, 16.9.4).
module top(input clk, input a, output logic b, output logic c);
  logic [3:0] d;
  clocking ck1 @(posedge clk);
    default input #10ns output #5ns;
    input a;
    output b;
    output #3ns c;
    input #1step output negedge #2 sum = a + d[0];
    inout d;
  endclocking
  default clocking ck1;
  global clocking gck @(posedge clk); endclocking
  always @(ck1) begin
    ck1.b <= ck1.a;
    ck1.d <= 4'h3;
  end
  initial @(ck1) c = ck1.sum;
  assert property (a |=> b);
  assert property (@(posedge clk) $rose_gclk(a) |-> $future_gclk(b));
  always @($global_clock) d <= d + 1;
endmodule

module top2(input clk);
  default clocking @(posedge clk);
    default input #1 output #2;
  endclocking
endmodule
