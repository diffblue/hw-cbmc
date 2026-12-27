module main(input clk);
  reg a = 0, b = 0;

  always @(posedge clk) begin
    a <= b;
    b <= a;
  end

  // Neither property is 1-inductive on its own,
  // but they are inductive together.
  p1: assert property (@(posedge clk) a == 0);
  p2: assert property (@(posedge clk) b == 0);
endmodule
