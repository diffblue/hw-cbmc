module sub(output wire [1:0] q);
  assign q[0] = 1'b1;
endmodule

module main(input clk);

  // v[1] is defined in this module, v[0] by the instance
  wire [1:0] v;
  assign v[1] = 1'b0;
  sub s(.q(v));

  p0: assert property (@(posedge clk) v == 2'b01);
  p1: assert property (@(posedge clk) v == 2'b10);

endmodule
