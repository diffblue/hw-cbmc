module sub(input [3:0] a, output [3:0] y);
  assign y = a;
endmodule

module sub_signed(input signed [7:0] a, output [7:0] y);
  assign y = a;
endmodule

module main(input clk);

  parameter P = 8'b1010_x0z1;

  wire [3:0] y0, y1, y2;
  wire [7:0] y3;

  // part-selects with and without x/z bits on input ports
  sub u0(.a(P[3:0]), .y(y0));
  sub u1(.a(P[7:4]), .y(y1));

  // literals with x/z bits on input ports
  sub u2(.a(4'bx0z1), .y(y2));
  sub_signed u3(.a(4'sbz01x), .y(y3));

  // The ports are two-valued, and receive the value that a continuous
  // assignment to a two-valued net would: x reads 0, z reads 1.
  p0: assert property (@(posedge clk) y0 == 4'b0011);
  p1: assert property (@(posedge clk) y1 == 4'b1010);
  p2: assert property (@(posedge clk) y2 == 4'b0011);
  p3: assert property (@(posedge clk) y3 == 8'b1111_1010);

  // the model has states
  n0: assert property (@(posedge clk) 0);

endmodule
