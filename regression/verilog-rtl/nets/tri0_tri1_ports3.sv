module sub_var(input var logic [1:0] a, output [1:0] o);
  assign o = a;
endmodule

module sub_net(input [1:0] a, output [1:0] o);
  assign o = a;
endmodule

module sub_wide(input [5:0] a, output [5:0] o);
  assign o = a;
endmodule

module sub_gate(input [1:0] a, output [1:0] o);
  // drives a[0] (port coercion, 1800-2017 23.3.3.1)
  not g(a[0], 1'b1);
  assign o = a;
endmodule

module main(input clk, input [3:0] d);

  // tri0 and tri1 nets without a driver that are connected to input
  // ports, by a connection that is not followed bit by bit: reading the
  // net through an input port does not drive it (1800-2017 6.6.5, 23.3.3).
  tri1 [1:0] t0; wire [1:0] o0;
  tri1 [3:0] t1; wire [1:0] o1;
  tri0 [3:0] t2; wire [1:0] o2;
  tri1 [3:0] t3; wire [5:0] o3;
  tri1 [3:0] t4; wire [1:0] o4;

  sub_var  u0(.a(t0), .o(o0));    // input variable
  sub_var  u1(.a(t1), .o(o1));    // truncates
  sub_net  u2(.a(t2), .o(o2));    // truncates
  sub_wide u3(.a(t3), .o(o3));    // extends
  sub_gate u4(.a(t4), .o(o4));    // truncates; the instance drives a[0]

  assign t1[3] = d[3];

  p0: assert property (@(posedge clk) t0 == 2'b11 && o0 == 2'b11);
  p1: assert property (@(posedge clk) t1 == {d[3], 3'b111} && o1 == 2'b11);
  p2: assert property (@(posedge clk) t2 == 4'b0000 && o2 == 2'b00);
  p3: assert property (@(posedge clk) t3 == 4'b1111 && o3 == 6'b001111);
  // the instance drives t4[0] through its port
  p4: assert property (@(posedge clk) t4[0] == 1'b0);
  p5: assert property (@(posedge clk) t4[0] == 1'b1);
  p6: assert property (@(posedge clk) d == 4'd5);

endmodule
