module sub(input [3:0] a, output [3:0] o);
  assign o = a;
endmodule

module main(input clk);
  wire [3:0] o;
  sub u(.a(4'bx0z1), .o(o));

  // the known bits of the value reach the output
  p0: assert property (@(posedge clk) o[2] == 0 && o[0] == 1);

  // fails
  p1: assert property (@(posedge clk) 0);
endmodule
