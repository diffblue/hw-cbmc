module main(input clk);
  reg [1:0] c = 0;
  reg a = 0, b = 0;

  always @(posedge clk) begin
    c <= c + 1;
    a <= b;
    b <= a;
  end

  p1: assert property (@(posedge clk) a == 0);
  p2: assert property (@(posedge clk) b == 0);
  // not of the form AG p
  p3: assert property (@(posedge clk) s_eventually c == 3);
  p4: assert property (@(posedge clk) a |=> !a);
  p5: cover property (@(posedge clk) c == 3);
endmodule
