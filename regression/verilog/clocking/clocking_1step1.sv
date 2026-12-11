module main(input clk, input a, input b, output logic c);

  reg [3:0] x = 0;
  always @(posedge clk) x <= x + 1;

  // 1800-2017 14.4: the skew 1step
  clocking ck1 @(posedge clk);
    default input #1step output #0;
    input #1step a;
    input posedge #1step b;
    input #1step output #2 c;
  endclocking

  p1: assert property (@(posedge clk) x <= 3);
  p2: assert property (@(posedge clk) x <= 2);

endmodule
