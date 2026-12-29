// All reads of v in the definition of v, direct or via auxiliary wires,
// yield the same non-deterministic value.
module main(input clk);

  logic [7:0] v, t;

  always_comb begin
    t = v;
    for(int i = 0; i < 30; i++)
      t = t + v;
    v = t - v * 8'd31;
  end

  p0: assert final (v == 0);

endmodule
