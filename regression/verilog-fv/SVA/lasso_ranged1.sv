module main(input clk, input i);

  // st is 0 (s), 1 (t) or 2 (u): s -> s or t, t -> u, u -> u.
  reg [1:0] st = 0;

  always @(posedge clk)
    case(st)
      0: st <= i ? 1 : 0;
      default: st <= 2;
    endcase

  wire x = st == 1;

  // Both hold: every path either stays in s forever or reaches u and
  // stays there, and x is false in both.
  initial p0: assert property (s_eventually (always [0:3] !x));
  initial p1: assert property (s_eventually (always [0:2] nexttime !x));

endmodule
