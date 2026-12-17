module main(input clk, input logic [3:0] u);

  localparam logic [3:0] L = 4'bx;

  // the relations with a bound that has x or z are x
  p0: assert property (@(posedge clk) u < 5 |-> !(u inside {[4'd5:L]}));
  p1: assert property (@(posedge clk) u > 5 |-> !(u inside {[L:4'd5]}));
  p2: assert property (@(posedge clk) !(4'd3 inside {[4'd5:4'bx]}));
  p3: assert property (@(posedge clk) 4'd3 inside {[4'd1:4'bz], 4'd3});
  p4: assert property (@(posedge clk) u inside {[L:L], u});

  // x
  n0: assert property (@(posedge clk) u inside {[L:L]});
  n1: assert property (@(posedge clk) 4'bx0z1 inside {[4'd0:4'd15]});

endmodule
