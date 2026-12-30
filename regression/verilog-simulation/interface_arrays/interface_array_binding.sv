// Arrays of interface instances connected to the interface ports of arrays
// of instances (1800-2017 23.3.3.5)
interface pif #(parameter W = 8);
  logic [W-1:0] a;
endinterface
module sub(pif s, output [7:0] o);
  assign o = s.a;
endmodule
module gen(interface s, input [7:0] k);
  assign s.a = k;
endmodule
module cell2(pif s, input [7:0] k);
  assign s.a = k;
endmodule
module main;
  // pairwise, left index to left index
  pif arr[0:1]();
  assign arr[0].a = 8'd10;
  assign arr[1].a = 8'd11;
  wire [7:0] o0, o1;
  sub s[1:0](.s(arr), .o({o1, o0}));

  // slices
  pif q[0:3](), d[3:0]();
  assign q[0].a = 0, q[1].a = 1, q[2].a = 2, q[3].a = 3;
  assign d[0].a = 0, d[1].a = 1, d[2].a = 2, d[3].a = 3;
  wire [15:0] p0, p1, p2, p3, p4;
  sub t0[0:1](q[1:2], p0);
  sub t1[0:1](q[1+:2], p1);
  sub t2[0:1](q[2-:2], p2);
  sub t3[0:1](d[2:1], p3);
  sub t4[0:1](d[1+:2], p4);

  // two dimensions, written by the instances
  pif m[0:1][2:0]();
  cell2 c[1:0][0:2](.s(m), .k({8'd1, 8'd2, 8'd3, 8'd4, 8'd5, 8'd6}));

  // other parameter value, generic interface port, implicit connection
  pif #(4) w[2]();
  gen g[2](.s(w), .k(8'h75));
  pif i[2]();
  if (1) begin : b
    pif s[2]();
    wire [15:0] o;
    assign s[0].a = 21, s[1].a = 22;
    sub e[1:0](.*);
    sub f[1:0](.s, .o());
  end
  initial begin
    #1;
    $display("%0d %0d", o1, o0);
    $display("%h %h %h %h %h", p0, p1, p2, p3, p4);
    $display("%0d %0d %0d %0d %0d %0d", m[0][2].a, m[0][1].a, m[0][0].a, m[1][2].a, m[1][1].a, m[1][0].a);
    $display("%h %h %0d", w[0].a, w[1].a, $bits(w[1].a));
    $display("%h %0d %0d", b.o, b.f[1].s.a, b.f[0].o);
  end

endmodule
