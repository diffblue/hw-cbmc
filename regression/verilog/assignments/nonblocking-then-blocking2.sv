module main(input clk, input c, input [3:0] a, b);

  // A blocking assignment that follows a nonblocking assignment to the same
  // variable.  The update of the nonblocking assignment is done last
  // (1800-2017 4.9.3, 10.4.2), but only on the paths that execute it.
  reg [3:0] x, y;

  always @(posedge clk) begin
    if(c)
      x <= a;
    x = b;
  end

  always @(posedge clk) begin
    if(c)
      y[1:0] <= a[1:0];
    else
      y[3:2] <= a[3:2];
    y = b;
  end

  p0: assert property (@(posedge clk) 1 |=> x == $past(c ? a : b));
  p1: assert property (@(posedge clk)
    1 |=> y == $past(c ? {b[3:2], a[1:0]} : {a[3:2], b[1:0]}));

  // the blocking assignment is not ignored, and does not win
  p2: assert property (@(posedge clk) 1 |=> $past(c) || x == $past(x));
  p3: assert property (@(posedge clk) 1 |=> x == $past(b));

endmodule
