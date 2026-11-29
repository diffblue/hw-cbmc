module main(input clk, input a);

  reg [2:0] c = 0;
  reg x = 0;

  always @(posedge clk) begin
    c <= c + 1;
    x <= a;
  end

  // c wraps around, so c==5 recurs forever; expected to pass.
  p0: assert property (s_eventually [1:$] c == 5);

  // s_eventually [i:$] p is s_nexttime[i] s_eventually p (1800-2017
  // F.3.4.3.9), a liveness property.  Refuted by a lasso in which a and
  // hence x stay 0.  The state (c, x) repeats after 8 cycles.
  p1: assert property (s_eventually [1:$] x);

  // not always [2:$] p is s_eventually [2:$] not p; expected to pass.
  p2: assert property (not always [2:$] c != 5);

endmodule
