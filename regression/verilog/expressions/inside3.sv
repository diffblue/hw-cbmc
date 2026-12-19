module main(input clk, input [7:0] a, input [7:0] b);

  // The set membership operator (1800-2017 11.4.13) with two-valued and
  // four-valued operands in any order. The first operand, the values and
  // the bounds of the value ranges are converted to one type.
  wire [7:0] w = a ^ b; // four-valued
  wire [3:0] wv = a[3:0];
  bit [7:0] t;          // two-valued
  bit [3:0] tt;

  always_comb begin
    t = b;
    tt = b[3:0];
  end

  // a two-valued first operand; the four-valued value is not the first one
  p0: assert property (@(posedge clk)
    (tt inside {4'd2, wv}) == (tt == 2 || tt == wv));
  p1: assert property (@(posedge clk)
    (tt inside {4'd2, 4'd3, w[3:0]}) == (tt == 2 || tt == 3 || tt == w[3:0]));
  p2: assert property (@(posedge clk)
    (t[3:0] inside {4'd2, {w[6 +: 2], a[5 -: 2]}}) ==
    (t[3:0] == 2 || t[3:0] == {w[7:6], a[5:4]}));

  // the four-valued value is the first one
  p3: assert property (@(posedge clk)
    (tt inside {w[3:0], 4'd2, 4'd3}) == (tt == 2 || tt == 3 || tt == w[3:0]));

  // a four-valued first operand, which is a part-select
  p4: assert property (@(posedge clk)
    (a[3:0] inside {4'd2, tt}) == (a[3:0] == 2 || a[3:0] == tt));
  p5: assert property (@(posedge clk)
    (a[3:0] inside {tt, w[7:4], 4'd2}) ==
    (a[3:0] == 2 || a[3:0] == tt || a[3:0] == w[7:4]));

  // value ranges with one four-valued bound
  p6: assert property (@(posedge clk)
    (tt inside {[4'd2:wv]}) == (tt >= 2 && tt <= wv));
  p7: assert property (@(posedge clk)
    (tt inside {[w[3:0]:4'd9], 4'd1}) ==
    (tt == 1 || (tt >= w[3:0] && tt <= 9)));
  p8: assert property (@(posedge clk)
    (wv inside {[tt:4'd9]}) == (wv >= tt && wv <= 9));

  // the lower bound is two-valued, the upper bound and the first operand
  // are four-valued; this holds trivially
  p13: assert property (@(posedge clk) wv inside {[4'd0:wv]});

  // a value range and a four-valued value, in both orders
  p9: assert property (@(posedge clk)
    (tt inside {[4'd2:4'd5], w[3:0]}) ==
    (tt == w[3:0] || (tt >= 2 && tt <= 5)));
  p10: assert property (@(posedge clk)
    (tt inside {w[3:0], [4'd2:4'd5]}) ==
    (tt == w[3:0] || (tt >= 2 && tt <= 5)));

  // values of different widths, in both orders
  p11: assert property (@(posedge clk)
    (tt inside {4'd2, 8'd3, wv}) == (tt == 2 || tt == 3 || tt == wv));
  p12: assert property (@(posedge clk)
    (tt inside {wv, 8'd3, 4'd2}) == (tt == 2 || tt == 3 || tt == wv));

  // these do not hold
  n0: assert property (@(posedge clk) tt inside {4'd2, wv});
  n1: assert property (@(posedge clk) !(tt inside {[4'd2:wv]}));

endmodule
