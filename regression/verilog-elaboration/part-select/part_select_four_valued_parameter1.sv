module main(input clk, input [1:0] i);

  // Part-selects of a localparam whose value has x and z bits
  // (1800-2017 7.4.3, 11.5.1).  Only the known bits [7:4] are checked.
  localparam logic [7:0] P = 8'b1010_x0z1;

  p0: assert property (@(posedge clk) P[7:4] == 4'b1010);
  p1: assert property (@(posedge clk) !i[0] || P[i[0]*4 +: 4] == 4'b1010);
  p2: assert property (@(posedge clk) !i[0] || P[i[0]*4+3 -: 4] == 4'b1010);
  p3: assert property (@(posedge clk) P[7:4] == 4'b0101);

endmodule
