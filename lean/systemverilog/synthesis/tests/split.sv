// Aggregates assembled from members of other aggregates (7.2): the
// drivers are split into their parts, so that the dependency of member b
// on member a is not a combinational loop.
typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;

module split(input sel, input [3:0] x, output [3:0] y);
  s_t r;
  wire [3:0] t;
  assign r = sel ? '{a: x, b: t} : '{a: x, b: 4'd0};
  assign t = r.a + 4'd1;
  assign y = r.b;
endmodule
