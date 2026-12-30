// several top-level modules given with --top; C is not part of the design
module A(input [3:0] x, output [3:0] y);
  assign y = ~x;
endmodule

module B(input [1:0] a, output [1:0] b);
  assign b = a + 1;
endmodule

module C(input i, output o);
  assign o = i;
endmodule
