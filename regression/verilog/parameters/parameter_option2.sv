module main(input clk);

  parameter [7:0] TAPS = 8'h00;
  localparam LOCAL = 1;

  reg [7:0] r = 0;

  p1: assert property (@(posedge clk) r == 0 |-> TAPS == 8'h2d);

endmodule
