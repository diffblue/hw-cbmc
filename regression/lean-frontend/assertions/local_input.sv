module main(input clk, input [3:0] i);
  reg [3:0] x = 0;
  wire a = 1, b = 0;
  always @(posedge clk) x <= x + 1;

  sequence s0(local input logic v); v; endsequence
  sequence s1(local input logic [3:0] v); ##1 x == 4'(v + 1); endsequence
  // an actual with the name of another formal
  sequence s2(local input logic a, local input logic x); !a && x; endsequence
  sequence s3(local input logic [3:0] v); 1 ##1 1 [*2] ##1 v == $past(i, 3); endsequence
  // the actual is converted to the type of the formal
  sequence s4(local input logic [1:0] v); v == x; endsequence
  sequence s5(local input logic [3:0] v); ##[1:2] x == v; endsequence
  property q(local input logic [3:0] v); x == 3 |=> ##1 v == 3; endproperty

  p0: assert property (@(posedge clk) s0(b));
  p1: assert property (@(posedge clk) s1(x));
  p2: assert property (@(posedge clk) s2(b, a));
  p3: assert property (@(posedge clk) s3(i));
  p4: assert property (@(posedge clk) s4(x));
  // `v` is read at a varying distance from the start: not supported
  p5: assert property (@(posedge clk) s5(x));
  p6: assert property (@(posedge clk) q(x));
endmodule
