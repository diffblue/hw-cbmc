// An array of interface instances connected to the interface port of an
// array of instances: the elements are bound pairwise, left index to left
// index (1800-2017 23.3.3.5).
interface pif;
  logic [7:0] a;
endinterface

module sub(pif s, output [7:0] o);
  assign o = s.a;
endmodule

module source(pif s, input [7:0] k);
  assign s.a = k;
endmodule

module main(input [7:0] x, y);
  pif arr[0:1]();
  assign arr[0].a = x;
  assign arr[1].a = y;
  wire [7:0] o0, o1;
  sub s[1:0](.s(arr), .o({o1, o0}));
  p0: assert final (o1 == x && o0 == y);

  // a slice, and the elements are driven by the instances
  pif q[3:0]();
  source d[0:3](q, {x, y, 8'd1, 8'd2});
  wire [15:0] o;
  sub t[0:1](q[2:1], o);
  p1: assert final (o == {y, 8'd1});

  // fails for x != y
  p2: assert final (o1 == y);
endmodule
