module main(input clk, input a, output logic b, output logic c);

  // 1800-2017 14.3: clocking items with skews
  clocking ck1 @(posedge clk);
    default input #10ns output #5ns;
    input a;
    output b;
    output #3ns c;
    input posedge a;
    output negedge b;
  endclocking

endmodule
