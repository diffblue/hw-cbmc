module main(input clk, input a);

  // constant, by way of other nets
  wire [3:0] ones = '1;
  wire all = ones == 15;
  wire both = all & ones[2];
  initial p0: assert (both);
  initial p1: assert (a || both);

  // the driven bit is constant, the other one is nondeterministic
  wire [1:0] partly;
  assign partly[0] = 1;
  initial p2: assert (partly[0]);
  initial p3: assert (partly[1]);

  // nondeterministic
  wire undriven;
  initial p4: assert (undriven);

  // a register is not constant, even if it never changes
  reg q = 1;
  always @(posedge clk) q <= q;
  initial p5: assert (q);

  initial p6: assert (a);

endmodule
