module main(input clk);

  localparam N = 2;

  // count up
  int x = 0;

  always_ff @(posedge clk)
    x++;

  // 1800-2017 16.12.10: the index is a constant expression.
  p0: assert property (x == 0 |-> nexttime[N+1] x == 3);
  p1: assert property (x == 0 |-> s_nexttime[N+1] x == 3);
  p2: assert property (x == 0 |-> nexttime[N-2] x == 0);

  // these fail
  p3: assert property (x == 0 |-> nexttime[N+1] x == 2);
  p4: assert property (x == 0 |-> s_nexttime[N+1] x == 2);

endmodule
