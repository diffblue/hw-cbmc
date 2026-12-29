// A repeat statement whose count has x or z bits does not execute its
// body (1800-2017 12.7.2).
module main(input clk);
  localparam [1:0] P = 2'b1x;
  localparam [1:0] Q = 2'b10;
  reg [7:0] a, b, c, d, e, f;

  always_comb begin
    a = 0;
    b = 0;
    c = 0;
    d = 0;
    e = 0;
    f = 0;
    // a literal with an x bit
    repeat(2'b1x)
      a = a + 1;
    // a literal with a z bit
    repeat(2'bz1)
      b = b + 1;
    // a parameter with an x bit
    repeat(P)
      c = c + 1;
    // an expression whose value is x
    repeat(2'b1x + 1)
      d = d + 1;
    // known counts
    repeat(2'b10)
      e = e + 1;
    repeat(Q)
      f = f + 1;
  end

  p0: assert property (@(posedge clk) a == 0);
  p1: assert property (@(posedge clk) b == 0);
  p2: assert property (@(posedge clk) c == 0);
  p3: assert property (@(posedge clk) d == 0);

  // the loops with a known count are executed
  p4: assert property (@(posedge clk) e == 2);
  p5: assert property (@(posedge clk) f == 2);
endmodule
