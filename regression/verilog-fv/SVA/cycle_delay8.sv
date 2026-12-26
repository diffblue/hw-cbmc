module main(input clk);

  reg [2:0] x;
  reg a;

  initial begin x = 0; a = 0; end

  always @(posedge clk) begin
    x <= x + 1;
    a <= x == 2;
  end

  // x counts 0, 1, ..., 7, 0, ...; a is 1 at cycle 3 only (mod 8)

  // 1800-2017 16.9.2: f ##[0:to] g matches with zero delay, which is
  // fusion, and with positive delay.

  // zero delay
  p0: assert property (x == 3 |-> strong(a ##[0:$] x == 3));
  p1: assert property (x == 3 |-> strong(a ##[0:0] x == 3));
  p2: assert property (x == 3 |-> strong(a ##[0:2] x == 3));

  // positive delay
  p3: assert property (x == 3 |-> strong(a ##[0:$] x == 5));
  p4: assert property (x == 3 |-> strong(a ##[0:2] x == 5));
  p5: assert property (x == 3 |-> strong(a ##[0:$] (x == 6 ##1 x == 7 ##1 x == 0)));

  // no match
  p6: assert property (x == 3 |-> strong(a ##[0:0] x == 5));
  p7: assert property (x == 3 |-> strong(a ##[0:1] x == 5));

  // a sequence that admits an empty match on the lhs: the empty match
  // does not match with ##0, and empty ##n is ##(n-1) for n > 0
  p8: assert property (x == 3 |-> strong((x == 4)[*0:1] ##[0:0] x == 3));
  p9: assert property (x == 3 |-> strong((x == 4)[*0:1] ##[0:1] x == 3));

endmodule
