module inv(input [3:0] a, output [3:0] y);
  assign y = ~a;
endmodule

module main(input [3:0] a, input [3:0] b);

  // Elements of arrays of wires driven by output ports of instances.
  // Each port connection is an equality on an element with a constant
  // index, which defines the bits of the element.
  wire [3:0] u [0:1];
  wire [3:0] d [1:0];

  inv iu0(a, u[0]);
  inv iu1(b, u[1]);
  inv id0(a, d[0]);
  inv id1(b, d[1]);

  p0: assert final (u[0] == ~a && u[1] == ~b && d[0] == ~a && d[1] == ~b);

endmodule
