module main(input clk);
  // first sub-circuit
  reg a = 0, b = 0;

  // second sub-circuit, independent of the first
  reg [2:0] c = 0;

  always @(posedge clk) begin
    a <= b;
    b <= a;
    c <= (c == 3) ? 0 : c + 1;
  end

  p1: assert property (@(posedge clk) a == 0);
  p2: assert property (@(posedge clk) b == 0);

  // true, but not 1-inductive
  p3: assert property (@(posedge clk) c != 7);
endmodule
