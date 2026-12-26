module main(input clk, input i, input [1:0] j);

  // Reads with a variable index from arrays whose elements all have the
  // same value, given by an assignment pattern (1800-2017 7.4, 10.9.1).
  logic [7:0] q [0:1];
  logic [7:0] s [0:3];
  logic [7:0] r, t;

  always_comb begin
    q = '{0, 0};
    s = '{default: 5};
    r = q[i];
    t = s[j];
  end

  p0: assert property (@(posedge clk) r == 0);
  p1: assert property (@(posedge clk) t == 5);
  p2: assert property (@(posedge clk) t == r);

endmodule
