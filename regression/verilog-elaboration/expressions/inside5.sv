module main(input clk, input [7:0] v);

  // The set membership operator with a value range (1800-2017 11.4.13),
  // where the first operand is four-valued: a part-select of a
  // four-valued vector (1800-2017 11.5.1), and a four-valued variable.
  // The bounds of the range are two-valued.
  logic [3:0] u;
  assign u = v[7:4];

  p0: assert property (@(posedge clk)
    (v[3:0] inside {[4'd4:4'd6]}) == (v[3:0] >= 4 && v[3:0] <= 6));
  p1: assert property (@(posedge clk)
    (u inside {4'd1, [4'd4:4'd6]}) == (u == 1 || (u >= 4 && u <= 6)));
  p2: assert property (@(posedge clk) v[3:0] inside {[4'd4:4'd6]});

endmodule
