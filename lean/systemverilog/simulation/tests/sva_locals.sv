// Local variables of sequences and properties (16.10) and sequence match
// items (16.11): each match thread has its own copy of the variables.
module top;
  logic clk = 0;
  logic v = 1;
  logic [7:0] d = 0, r1 = 0, r2 = 0;
  always #5 clk = ~clk;
  // r2 is d delayed by two ticks
  always @(posedge clk) begin d <= d + 1; r1 <= d; r2 <= r1; end

  // an assignment in a sequence expression, read after a delay
  sequence s_pipe;
    logic [7:0] x;
    (v, x = d) ##2 (r2 == x);
  endsequence
  a_seq: assert property (@(posedge clk) s_pipe)
    else $display("FAIL a_seq t=%0t", $time);
  // the same in a property, with the variable in the consequent
  property p_pipe;
    logic [7:0] x;
    (v, x = d) |-> ##2 (r2 == x);
  endproperty
  a_prop: assert property (@(posedge clk) p_pipe)
    else $display("FAIL a_prop t=%0t", $time);
  // wrong by one: fails at every attempt
  property p_bad;
    logic [7:0] x;
    (v, x = d) |-> ##2 (r2 == x + 8'd1);
  endproperty
  a_bad: assert property (@(posedge clk) disable iff (d > 3) p_bad)
    else $display("FAIL a_bad t=%0t", $time);

  // local input formal argument: initialized with the actual argument
  sequence s_chk(local input logic [7:0] a);
    ##2 (r2 == a);
  endsequence
  property p_formal;
    logic [7:0] x;
    (v, x = d) |-> s_chk(x);
  endproperty
  a_formal: assert property (@(posedge clk) p_formal)
    else $display("FAIL a_formal t=%0t", $time);
  // a local formal does not follow its actual: `d` changes in the meantime
  sequence s_chk_d(local input logic [7:0] a);
    ##2 (r2 == a);
  endsequence
  a_formal_d: assert property (@(posedge clk) s_chk_d(d))
    else $display("FAIL a_formal_d t=%0t", $time);

  // increments in a repetition
  sequence s_cnt(n_end);
    int n;
    (1, n = 0) ##1 (1, n++)[*3] ##0 (n == n_end);
  endsequence
  a_cnt: assert property (@(posedge clk) s_cnt(3))
    else $display("FAIL a_cnt t=%0t", $time);
  a_cnt4: assert property (@(posedge clk) s_cnt(4))
    else $display("FAIL a_cnt4 t=%0t", $time);

  // a declaration with an initial value
  sequence s_init;
    int x = 5;
    (1, x++) ##1 (x == 6);
  endsequence
  a_init: assert property (@(posedge clk) s_init)
    else $display("FAIL a_init t=%0t", $time);

  // `or`: the threads of the antecedent are checked separately
  property p_or;
    int x;
    ((1, x = 1) or (1, x = 2)) |-> ##1 (x == 1);
  endproperty
  a_or: assert property (@(posedge clk) disable iff (d > 1) p_or)
    else $display("FAIL a_or t=%0t", $time);
  // ... but a sequence needs only one match
  sequence s_or;
    int x;
    ((1, x = 1) or (1, x = 2)) ##1 (x == 1);
  endsequence
  a_or_seq: assert property (@(posedge clk) s_or)
    else $display("FAIL a_or_seq t=%0t", $time);

  // threads of a range delay: only the matching delay passes
  sequence s_rng;
    logic [7:0] x;
    (v, x = d) ##[1:3] (d == x + 8'd2);
  endsequence
  a_rng: assert property (@(posedge clk) s_rng)
    else $display("FAIL a_rng t=%0t", $time);

  // a subroutine call as a match item runs once per match
  a_item: assert property (@(posedge clk) disable iff (d > 2)
    (v, $display("item d=%0d", d)) |-> v);

  initial begin
    #75 $display("done");
    $finish;
  end
endmodule
