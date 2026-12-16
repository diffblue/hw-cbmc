module main(input clk, input [1:0] i);

  // The value of a parameter of a packed array type with two dimensions,
  // used as a whole: as a bit-select index and as a condition
  // (1800-2017 6.20.2, 7.4.1).
  localparam logic [1:0][1:0] P = 4'b0010;
  wire [7:0] v = {4'b0, i, i};
  wire b = v[P];
  wire [1:0] c = P ? 2'd1 : 2'd2;

  p0: assert property (@(posedge clk) b == i[0]);
  p1: assert property (@(posedge clk) c == 2'd1);
  p2: assert property (@(posedge clk) b == i[1]);

endmodule
