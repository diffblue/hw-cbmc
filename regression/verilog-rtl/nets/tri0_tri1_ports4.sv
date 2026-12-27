module sub(a, o);
  input signed [1:0] a; tri1 signed [1:0] a;
  output [1:0] o;
  assign o = a;
endmodule

module main(input clk, input i);

  // The concatenation is converted to the signed type of the port, which
  // only reinterprets its bits: the bits are connected one by one.
  wire w1, w0;
  wire [1:0] o0, o1;
  sub u0(.a({w1, w0}), .o(o0));

  wire v1, v0;
  assign v0 = i;
  sub u1(.a({v1, v0}), .o(o1));

  p0: assert property (@(posedge clk) o0 == 2'b11 && w1 && w0);
  p1: assert property (@(posedge clk) o1 == {1'b1, i});
  p2: assert property (@(posedge clk) i == 1'b1);

endmodule
