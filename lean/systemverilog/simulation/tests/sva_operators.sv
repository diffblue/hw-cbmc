// Sequence and property operators of concurrent assertions (16.9, 16.12)
// on a fixed trace of ten clock ticks (tick k at time 10k+5).  Each
// failure is reported by the else action at the tick where the attempt
// fails; the attempts that pass print nothing.
module tb;
  logic clk = 0;
  logic a, b, c;
  int k = 0;
  // sampled values, bit k at tick k:
  //   tick  0 1 2 3 4 5 6 7 8 9
  //   a     1 0 0 0 1 0 0 0 0 0
  //   b     1 1 0 1 1 0 1 1 0 0
  //   c     0 1 1 0 0 1 0 1 1 0
  localparam logic [9:0] PA = 10'b00_0001_0001;
  localparam logic [9:0] PB = 10'b00_1101_1011;
  localparam logic [9:0] PC = 10'b01_1010_0110;
  always #5 clk = ~clk;
  initial begin
    {a, b, c} = {PA[0], PB[0], PC[0]};
    repeat (9) begin
      @(negedge clk) k++;
      {a, b, c} = {PA[k], PB[k], PC[k]};
    end
  end
  initial #100 $finish;

  // the attempts at ticks 0 and 4 (where a holds); the expected failures
  // are given after each assertion as the times of their reports
  p_and:   assert property (@(posedge clk) a |-> (b ##1 c) and (b ##2 b)) else $display("%0t p_and", $time); // 25
  p_or:    assert property (@(posedge clk) a |-> (b ##1 !c) or (c ##2 b)) else $display("%0t p_or", $time); // 15 55
  p_isect: assert property (@(posedge clk) a |-> (b [*1:3]) intersect (##1 c)) else $display("%0t p_isect", $time); // 55
  p_within: assert property (@(posedge clk) a |-> (c ##1 b) within (1'b1 [*3])) else $display("%0t p_within", $time); // 25
  p_thru:  assert property (@(posedge clk) a |-> b throughout (##[1:2] c)) else $display("%0t p_thru", $time); // 55
  p_fm:    assert property (@(posedge clk) a |-> first_match(##[0:2] c) ##1 b) else $display("%0t p_fm", $time); // 25
  p_goto:  assert property (@(posedge clk) a |-> c [->2] ##1 b) else $display("%0t p_goto", $time); // 85
  p_ncons: assert property (@(posedge clk) a |-> c [=2] ##1 b) else $display("%0t p_ncons", $time); // 85
  p_rep:   assert property (@(posedge clk) a |-> b [*2:3] ##1 c) else $display("%0t p_rep", $time); // 55
  p_rep0:  assert property (@(posedge clk) a |-> b [*0:2] ##1 c) else $display("%0t p_rep0", $time); // none
  p_not:   assert property (@(posedge clk) a |-> not (b ##1 b)) else $display("%0t p_not", $time); // 15
  p_por:   assert property (@(posedge clk) (a |-> !b) or (a |=> !c)) else $display("%0t p_por", $time); // 15 55
  p_impl:  assert property (@(posedge clk) a implies c) else $display("%0t p_impl", $time); // 5 45
  p_fb:    assert property (@(posedge clk) a |-> (b ##1 c) #-# !b) else $display("%0t p_fb", $time); // 15
  p_fbn:   assert property (@(posedge clk) a |-> (b ##1 b) #=# c) else $display("%0t p_fbn", $time); // 55
  p_next:  assert property (@(posedge clk) a |-> nexttime [2] c) else $display("%0t p_next", $time); // 65
  p_alw:   assert property (@(posedge clk) a |-> always [1:3] (b ^ c)) else $display("%0t p_alw", $time); // 15 75
  p_ev:    assert property (@(posedge clk) a |-> eventually [2:3] (!b && !c)) else $display("%0t p_ev", $time); // 35 75
  p_sev:   assert property (@(posedge clk) a |-> s_eventually [1:2] b) else $display("%0t p_sev", $time); // none
  p_until: assert property (@(posedge clk) a |-> !c until (b && c)) else $display("%0t p_until", $time); // 55
  p_untw:  assert property (@(posedge clk) a |-> !c until_with (b && c)) else $display("%0t p_untw", $time); // 15 55
  p_suntw: assert property (@(posedge clk) a |-> b s_until_with c) else $display("%0t p_suntw", $time); // 55
  // attempts at every tick
  p_pand:  assert property (@(posedge clk) (a |-> b) and (b |-> ##1 c)) else $display("%0t p_pand", $time); // 45
  p_ifel:  assert property (@(posedge clk) if (a) ##1 b else c) else $display("%0t p_ifel", $time); // 35 55 65 95
  p_iff:   assert property (@(posedge clk) a iff (b && !c)) else $display("%0t p_iff", $time); // 35 65
endmodule
