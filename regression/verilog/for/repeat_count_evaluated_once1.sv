// The count of a repeat statement is evaluated once, before the loop
// (1800-2017 12.7.2). The body changes the variable that the count
// reads; this must not change the number of iterations.
module main(input clk);
  reg [7:0] x, n;

  always_comb begin
    x = 0;
    n = 3;
    repeat(n) begin
      n = n + 1;
      x = x + 1;
    end
  end

  // three iterations
  p0: assert property (@(posedge clk) x == 3 && n == 6);

  // should fail: the loop is executed
  p1: assert property (@(posedge clk) x == 0);
endmodule
