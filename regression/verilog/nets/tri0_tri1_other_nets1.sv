module sub(output [1:0] q);
endmodule

module main(input clk, input d);

  // Only tri0 and tri1 nets have a pull value (1800-2017 6.6.5). Nets
  // of the other types remain unconstrained when they have no driver,
  // also when they are next to tri0 and tri1 nets.
  tri0 t0;
  tri1 [1:0] t1;
  wire [1:0] w;
  triand ta;
  trior [1:0] to;
  trireg tr;
  assign t1[0] = d;
  assign w[0] = d;
  assign to[0] = d;

  // connected to a port without a driver
  wire [1:0] ws;
  triand [1:0] tas;
  sub s0(ws);
  sub s1(tas);

  p0: assert property (@(posedge clk) t0 == 0 && t1 == {1'b1, d});

  p1: assert property (@(posedge clk) w[1] == 0);
  p2: assert property (@(posedge clk) w[1] == 1);
  p3: assert property (@(posedge clk) ta == 0);
  p4: assert property (@(posedge clk) ta == 1);
  p5: assert property (@(posedge clk) to[1] == 0);
  p6: assert property (@(posedge clk) to[1] == 1);
  p7: assert property (@(posedge clk) tr == 0);
  p8: assert property (@(posedge clk) tr == 1);
  p9: assert property (@(posedge clk) ws == 0);
  p10: assert property (@(posedge clk) ws == 3);
  p11: assert property (@(posedge clk) tas == 0);
  p12: assert property (@(posedge clk) tas == 3);

endmodule
