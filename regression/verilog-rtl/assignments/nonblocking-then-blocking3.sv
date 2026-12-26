module main(input clk, input [3:0] a, b, input [1:0] i, j);

  // As nonblocking-then-blocking2.sv, with variable indices.  The update of
  // the nonblocking assignment is done last (1800-2017 4.9.3, 10.4.2).
  reg [3:0] x, y;
  reg [3:0] m [0:3];

  always @(posedge clk) begin
    x <= a;
    x[i] = b[0];
  end

  always @(posedge clk) begin
    y[i] <= a[0];
    y = b;
  end

  always @(posedge clk) begin
    m[i] <= a;
    m[j] = b;
  end

  p0: assert property (@(posedge clk) 1 |=> x == $past(a));
  p1: assert property (@(posedge clk) 1 |=> y[$past(i)] == $past(a[0]));
  p2: assert property (@(posedge clk) 1 |=> m[$past(i)] == $past(a));
  p3: assert property (@(posedge clk)
    i != j |=> m[$past(j)] == $past(b));

  // the blocking assignment does not win
  p4: assert property (@(posedge clk) 1 |=> x[$past(i)] == $past(b[0]));
  p5: assert property (@(posedge clk) 1 |=> y == $past(b));
  p6: assert property (@(posedge clk) 1 |=> m[$past(j)] == $past(b));

endmodule
