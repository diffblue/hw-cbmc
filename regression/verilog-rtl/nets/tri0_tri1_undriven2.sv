module sub(output wire q0, output wire q1, output wire [1:0] q2);
  // q0 and q1 are not driven; q2 is driven in part
  assign q2[0] = 1'b1;
endmodule

module main(input clk);

  // tri0 and tri1 nets connected to output ports that the instance does not
  // drive read their pull value 0 / 1 (1800-2017 6.6.5, 23.3.3.7).
  tri0 t0;
  tri1 t1;
  tri0 [1:0] v0;

  sub s(.q0(t0), .q1(t1), .q2(v0));

  p0: assert property (@(posedge clk) t0 == 1'b0);
  p1: assert property (@(posedge clk) t1 == 1'b1);
  p2: assert property (@(posedge clk) v0 == 2'b01);
  p3: assert property (@(posedge clk) t1 == 1'b0);

endmodule
