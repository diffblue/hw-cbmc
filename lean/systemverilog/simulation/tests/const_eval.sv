// Constant expressions evaluated by the elaborator (widths, generate
// conditions) agree with the values computed at run time.
package p;
  typedef struct packed { int unsigned XLEN; logic [3:0] k; } cfg_t;
  localparam cfg_t Cfg = '{XLEN: 16, k: 4'hA};
  function automatic int clog2(int unsigned v);
    int r = 0;
    v = v - 1;
    while (v > 0) begin
      v = v >> 1;
      r++;
    end
    return r;
  endfunction
endpackage

module top;
  import p::*;
  localparam logic [3:0] A = 4'd15 + 4'd1;
  localparam B = 4'd15 + 4'd1 == 4'd0;
  localparam int L = clog2(1000);
  localparam real R = 125000 / 6.4;
  localparam int W = $clog2($rtoi(R));
  localparam logic [7:0] S = 8'hA5;
  logic [A + 3:0] va;
  logic [L-1:0] vl;
  logic [W-1:0] vw;
  logic [Cfg.XLEN-1:0] vx;
  logic [S[7:4]-1:0] vs;
  if (~4'h0 == 4'hF) begin : g
    logic [clog2(17)-1:0] vg;
  end
  initial begin
    $display("A=%0d B=%0d L=%0d W=%0d R=%f", A, B, L, W, R);
    $display("bits: %0d %0d %0d %0d %0d %0d", $bits(va), $bits(vl), $bits(vw), $bits(vx), $bits(vs), $bits(g.vg));
    $display("run time: %0d %0d %0d %0d %0d", 4'd15 + 4'd1, 4'd15 + 4'd1 == 4'd0, clog2(1000), $clog2($rtoi(R)), S[7:4]);
    $display("cfg: %0d %h %h", Cfg.XLEN, Cfg.k, Cfg);
  end
endmodule
