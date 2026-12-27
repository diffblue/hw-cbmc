module main(input clk, input a, output logic b, output logic c);

  reg [3:0] x = 0;
  always @(posedge clk) x <= x + 1;

  // 1800-2017 14.3: clocking items with skews
  clocking ck1 @(posedge clk);
    default input #10ns output #5ns;
    input a;
    output b;
    output #3ns c;
    input posedge a;
    output negedge b;
  endclocking

  // the clocking items do not affect the rest of the module
  p1: assert property (@(posedge clk) x <= 3);
  p2: assert property (@(posedge clk) x <= 2);

endmodule
