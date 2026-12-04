module main(input clk);
  reg a = 0, b = 0;
  reg [2:0] c = 0;

  always @(posedge clk) begin
    a <= b;
    b <= a;
    c <= (c == 3) ? 0 : c + 1;
  end

  // p1 and p2 are inductive together.
  p1: assert property (@(posedge clk) a == 0);
  p2: assert property (@(posedge clk) b == 0);

  // true, but not 1-inductive
  p3: assert property (@(posedge clk) c != 7);
endmodule
