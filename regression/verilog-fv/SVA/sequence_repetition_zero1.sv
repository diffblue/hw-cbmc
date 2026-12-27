module main(input clk);

  localparam N = 1;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.9.2.1: [*0] is the empty match, and
  // (empty ##1 seq) is the same as (##0 seq).
  p0: assert property (x == 0 |-> (x == 5)[*N-1] ##1 x == 0);
  p1: assert property (x == 0 |-> (x == 5)[*0:N-1] ##1 x == 0);
  p2: assert property (x == 0 |-> (x == 5)[*0:0] ##1 x == 0);
  p3: assert property (x == 0 |-> 1[*N-1:N] ##1 x == 1);

  // these fail
  p4: assert property (x == 0 |-> 1[*N-1] ##1 x == 1);
  p5: assert property (x == 0 |-> 1[*0:N-1] ##1 x == 1);
  p6: assert property (x == 0 |-> 1[*0:0] ##1 x == 1);
  p7: assert property (x == 0 |-> 1[*N-1:N] ##1 x == 2);

  // (empty ##0 seq) does not match
  p8: assert property (x == 0 |-> 1[*0:N-1] ##0 x == 0);

endmodule
