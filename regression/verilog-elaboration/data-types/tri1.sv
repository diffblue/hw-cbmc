// 1800-2017 6.6.1: tri is identical to wire
module main(input [3:0] data, input enable);
  tri [3:0] t;
  tri u = enable;
  assign t = data;
  p0: assert final (t == data && u == enable);
endmodule
