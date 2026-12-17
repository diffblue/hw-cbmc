// 16.9.3: sampled value functions with an explicit clocking event.
module m (input logic clk, clk2, rst, input logic [3:0] a);
  logic r1, r2, r3, r4;
  logic [3:0] p;
  always_comb begin
    r1 = $rose(a[0], @(posedge clk));
    r2 = $fell(a[1], @(negedge clk2));
    r3 = $stable(a, @(clk));
    r4 = $changed(a, @(posedge clk iff !rst));
    p  = $past(a, 2, 1'b1, @(posedge clk));
  end
  assert property (@(posedge clk) $changed(a, @(posedge clk2)) |-> 1);
endmodule
