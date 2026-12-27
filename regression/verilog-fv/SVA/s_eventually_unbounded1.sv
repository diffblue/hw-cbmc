module main(input clk, input a);

  reg [2:0] c = 0;
  reg x = 0;
  reg [1:0] n = 0; // saturates at 3

  always @(posedge clk) begin
    c <= c + 1;
    x <= a;
    n <= n == 3 ? 3 : n + 1;
  end

  // c wraps around, so c==5 recurs forever; expected to pass.
  p0: assert property (s_eventually [1:$] c == 5);

  // s_eventually [i:$] p is s_nexttime[i] s_eventually p (1800-2017
  // F.3.4.3.9), a liveness property.  Refuted by a lasso in which a and
  // hence x stay 0.  The state (c, x) repeats after 8 cycles.
  p1: assert property (s_eventually [1:$] x);

  // not always [2:$] p is s_eventually [2:$] not p; expected to pass.
  p2: assert property (not always [2:$] c != 5);

  // n==2 holds at t=2 only.  Expected to pass.
  initial p3: assert property (s_eventually [2:$] n == 2);

  // The window starts after t=2, and n stays 3 forever; expected to fail.
  initial p4: assert property (s_eventually [3:$] n == 2);

  // The same via not always [3:$]; expected to fail.
  initial p5: assert property (not always [3:$] n != 2);

  // [0:$] is s_eventually; expected to pass.
  initial p6: assert property (s_eventually [0:$] n == 0);

endmodule
