// x reads q before q is assigned, and hence sees the value of q; the
// read of q in the definition of q itself is non-deterministic.
module main(input clk);

  logic [7:0] x, q;

  always_comb begin
    x = q;
    for(int i = 0; i < 30; i++)
      x = x + q;
    q = x;
  end

  p0: assert final (x == 8'(q * 8'd31));
  p1: assert final (q == x);

endmodule
