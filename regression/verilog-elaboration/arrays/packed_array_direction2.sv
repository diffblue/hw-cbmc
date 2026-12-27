module main(input clk, input [7:0] b, d);

  // Packed arrays are compared as vectors.  The leftmost elements are
  // compared with each other, irrespective of the direction of the ranges
  // (1800-2017 7.4.1, 11.4.5).
  logic [1:4][1:0] ascending;
  logic [4:1][1:0] descending;

  assign ascending = b;
  assign descending = d;

  p0: assert property (@(posedge clk) (ascending == descending) == (b == d));
  p1: assert property (@(posedge clk) (ascending != descending) == (b != d));
  p2: assert property (@(posedge clk) (ascending === descending) == (b == d));
  p3: assert property (@(posedge clk) ({ascending} == descending) == (b == d));

  // the elements are not matched by index
  r0: assert property (@(posedge clk) (ascending == descending) ==
    (b == {d[1:0], d[3:2], d[5:4], d[7:6]}));
  r1: assert property (@(posedge clk) ({ascending} == descending) ==
    (b == {d[1:0], d[3:2], d[5:4], d[7:6]}));

endmodule
