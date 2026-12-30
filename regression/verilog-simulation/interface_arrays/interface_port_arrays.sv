// Arrays of interface ports (1800-2017 25.4)
interface pif #(parameter W = 8);
  logic [W-1:0] a;
  modport src(output a);
  modport snk(input a);
endinterface
module show(pif b[0:1]);
  initial #1 $display("%m %0d %0d", b[0].a, b[1].a);
endmodule
module desc(pif.snk b[3:2]);
  initial #1 $display("%m %0d %0d", b[3].a, b[2].a);
endmodule
module drive #(N = 2)(pif.src b[N], input [7:0] k);
  for (genvar i = 0; i < N; i++) assign b[i].a = k + i;
endmodule
module mid(pif b[0:1]);
  show s(b);
  show r('{b[1], b[0]});
endmodule
module wide(interface b[2]);
  initial #1 $display("%m %0d %h", $bits(b[1].a), b[1].a);
endmodule
module dim2(pif b[0:1][0:2]);
  show s(b[1][1:2]);
  initial #1 $display("%m %0d %0d %0d %0d", b[0][0].a, b[0][2].a, b[1][0].a, b[1][2].a);
endmodule
module nonansi(b, x);
  pif b[0:1];
  output [7:0] x;
  assign x = b[0].a + b[1].a;
endmodule
module one(pif s, pif t[0:1]);
  initial #1 $display("%m %0d %0d %0d", s.a, t[0].a, t[1].a);
endmodule
module main;
  pif x(), y();
  pif q[0:3]();
  assign x.a = 20, y.a = 30;
  drive #(4) d(q, 8'd1);
  show s0('{x, y}), s1(q[1:2]), s2(q[3-:2]);
  desc s3(q[0:1]);
  mid m('{2{x}});
  mid m2(.b('{y, q[3]}));
  pif #(16) w[2]();
  assign w[1].a = 16'habcd;
  wide wi(w);
  dim2 e('{'{x, y, q[0]}, q[1:3]});
  wire [7:0] sum;
  nonansi n(.b(q[0:1]), .x(sum));
  // arrays of instances
  one o1[1:0](x, '{x, y});
  pif g[0:1][0:1]();
  for (genvar i = 0; i < 2; i++) for (genvar j = 0; j < 2; j++) assign g[i][j].a = 10 * i + j;
  one o2[1:0](q[0:1], g);
  if (1) begin : blk
    pif b[2]();
    drive dd(b, 8'd50);
    show i0(.*), i1(.b);
  end
  initial #1 $display("sum %0d", sum);
endmodule
