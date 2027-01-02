module main(input clk, input a, input b);
  reg q = 0;
  always @(posedge clk) q <= q | a;   // q stays high once a was high
  // fails: b and q may both be low when a is high
  p1: assert property (@(posedge clk) a |-> (b until q));
  // holds: weak, q stays high
  p2: assert property (@(posedge clk) a |=> (q until 1'b0));
  p3: assert property (@(posedge clk) a |=> (q until_with a));
  // fails: strong, a need not be high again
  p4: assert property (@(posedge clk) a |=> (q s_until_with a));
  // the negation of weak until, in an assumption-free cover
  c1: cover property (@(posedge clk) not (a |-> (b until q)));
endmodule
