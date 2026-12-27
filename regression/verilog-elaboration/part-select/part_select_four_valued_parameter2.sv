module sub #(parameter logic [7:0] P = 0) (output [3:0] r);
  assign r = P[7:4];
endmodule

module main(input clk, input [3:0] a);

  // A part-select of a module parameter whose value has an x bit, and of
  // a localparam with an x bit inside a concatenation (1800-2017 11.5.1,
  // 23.10.2).  Only known bits are checked.
  localparam logic [3:0] LP = 4'b10x1;
  wire [3:0] r;
  wire [3:0] v = {a[3:2], LP[3:2]};

  sub #(.P(8'b1010_x0x1)) u(.r(r));

  p0: assert property (@(posedge clk) r == 4'b1010);
  p1: assert property (@(posedge clk) v == {a[3:2], 2'b10});
  p2: assert property (@(posedge clk) v[1:0] == 2'b01);

endmodule
