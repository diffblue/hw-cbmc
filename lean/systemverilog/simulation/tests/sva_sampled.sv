// Sampled value functions (16.9.3) on operands of all kinds of expressions
// in concurrent assertions, and cover and assume (16.14).  v is 3k mod 16
// at tick k (time 10k+5):
//   tick  0 1 2 3 4  5  6 7 8 9
//   v     0 3 6 9 12 15 2 5 8 11
module tb;
  logic clk = 0;
  logic [3:0] v = 0;
  int k = 0;
  typedef struct packed { logic [1:0] hi, lo; } pair_t;
  pair_t s;
  logic [3:0] m [4] = '{4'd1, 4'd2, 4'd4, 4'd8};
  assign s = v;
  function automatic logic [3:0] add3(logic [3:0] x);
    return x + 4'd3;
  endfunction
  always #5 clk = ~clk;
  always @(negedge clk) begin
    v <= v + 4'd3;
    k <= k + 1;
  end
  initial #100 $finish;

  // v[3:2] is 0 0 1 2 3 3 0 1 2 2: unchanged at ticks 1, 5, 9
  l_sel:  assert property (@(posedge clk) k > 0 |-> $changed(v[3:2])) else $display("%0t l_sel", $time);
  // v[2:1] != 0 is 0 1 1 0 1 1 1 1 0 1: falls at ticks 3, 8
  l_idx:  assert property (@(posedge clk) k > 0 |-> !$fell(v[1 +: 2] != 0)) else $display("%0t l_idx", $time);
  // s.hi != 0 ? s.lo : 3 is 3 3 2 1 0 3 3 1 0 3: stable at ticks 1, 6
  l_mem:  assert property (@(posedge clk) k > 0 |-> !$stable(s.hi != 0 ? s.lo : 2'b11)) else $display("%0t l_mem", $time);
  // $countones(v) is 0 2 2 2 2 4 1 2 1 3: equal to two ticks before at 3, 4, 8
  l_fun:  assert property (@(posedge clk) k > 1 |-> $countones(v) != $countones($past(v, 2))) else $display("%0t l_fun", $time);
  // v rises from 0 mod 2 to 1 mod 2 at the odd ticks
  l_rose: assert property (@(posedge clk) k > 0 |-> $rose(v[0]) == k[0]) else $display("%0t l_rose", $time);
  // identities that hold at every tick after the first
  l_ins:  assert property (@(posedge clk) k > 0 |->
                           !({v[0], $past(v[0])} inside {2'b11, 2'b00}) &&
                           {2{v[0]}} != {2{$past(v[0])}}) else $display("%0t l_ins", $time);
  l_call: assert property (@(posedge clk) k > 0 |-> v == add3($past(v)) &&
                           4'(signed'($past(v)) + 4) == v + 4'd1) else $display("%0t l_call", $time);
  l_arr:  assert property (@(posedge clk) k > 0 |-> m[$past(v[1:0])] == 4'd1 << $past(v[1:0])) else $display("%0t l_arr", $time);
  l_past3: assert property (@(posedge clk) k > 2 |-> $past(v, 3) == v - 4'd9) else $display("%0t l_past3", $time);
  // disable iff: the attempts at the ticks 3 to 9 fail but are disabled
  l_dis:  assert property (@(posedge clk) disable iff (k > 2) v < 4'd9) else $display("%0t l_dis", $time);
  // assume behaves like assert in simulation (16.14.2): v is 12 at tick 4
  l_asm:  assume property (@(posedge clk) v != 4'd12) else $display("%0t l_asm", $time);
  // cover: the pass action runs for each match (16.14.3), at the ticks
  // where v is 5 after 2, that is 7
  l_cov:  cover property (@(posedge clk) v == 4'd2 ##1 v == 4'd5) $display("%0t l_cov", $time);
endmodule
