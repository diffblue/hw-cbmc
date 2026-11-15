// A loop with 64 iterations, with break and continue statements. The
// path condition and the value of n are linear in size as DAGs, but
// exponential as trees; before, this design ran out of memory.
module main(input clk, input [63:0] x);
  integer n;

  always @(*) begin
    n = 0;
    for(int i = 0; i < 64; i++) begin
      if(x[i]) break;
      if(x[63-i]) continue;
      n = n + 1;
    end
  end

  p0: assert property (@(posedge clk) n >= 0 && n <= 64);
  p1: assert property (@(posedge clk) x == 0 |-> n == 64);
  p2: assert property (@(posedge clk) x[0] |-> n == 0);
  p3: assert property (@(posedge clk) x == 64'h8000_0000_0000_0000 |-> n == 62);
  p4: assert property (@(posedge clk) x == 64'h8000_0100_0000_0000 |-> n == 38);
  p5: assert property (@(posedge clk) x == 64'h00ff_0000_0000_ff00 |-> n == 8);
  // fails: n is 64 when x is 0
  p6: assert property (@(posedge clk) n < 64);
endmodule
