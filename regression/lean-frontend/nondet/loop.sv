module main(input clk, input [3:0] x);
  // a loop through two nets: any consistent value
  wire a, b;
  assign a = b;
  assign b = a;
  // a range that depends on itself is nondeterministic
  wire [3:0] u;
  assign u[1:0] = x[1:0];
  assign u[3:2] = ~u[3:2] & u[1:0];
  // not a loop: every bit depends on the bit below it
  wire [3:0] v;
  assign v = {v[2:0], x[0]};

  p0: assert property (@(posedge clk) a == b);
  p1: assert property (@(posedge clk) a);
  p2: assert property (@(posedge clk) !a);
  p3: assert property (@(posedge clk) u[1:0] == x[1:0]);
  p4: assert property (@(posedge clk) (u[3:2] & ~u[1:0]) == 0);
  p5: assert property (@(posedge clk) u[3:2] == 0);
  p6: assert property (@(posedge clk) v == {4{x[0]}});
endmodule
