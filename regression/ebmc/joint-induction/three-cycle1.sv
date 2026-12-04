module main(input clk);
  reg a = 0, b = 0, c = 0;

  always @(posedge clk) begin
    a <= c;
    b <= a;
    c <= b;
  end

  // a == b == c == 0 always, but not 1-inductive.
  // Jointly 1-inductive.
  p1: assert property (@(posedge clk) a == 0);
  p2: assert property (@(posedge clk) b == 0);
  p3: assert property (@(posedge clk) c == 0);
endmodule
