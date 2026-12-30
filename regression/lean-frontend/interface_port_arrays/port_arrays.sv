// Arrays of interface ports (1800-2017 25.4)
interface pif;
  logic [7:0] a;
  modport src(output a);
  modport snk(input a);
endinterface

module drive #(N = 2)(pif.src b[N], input [7:0] k);
  for (genvar i = 0; i < N; i++) assign b[i].a = k + i;
endmodule

module pair(pif.snk b[1:0], output [15:0] o);
  assign o = {b[1].a, b[0].a};
endmodule

module main(input [7:0] k);
  pif q[0:3]();
  drive #(4) d(q, k);

  wire [15:0] o0, o1, o2;
  pair u0(q[1:2], o0);
  pair u1('{q[3], q[0]}, o1);
  p0: assert final (o0 == {8'(k + 1), 8'(k + 2)});
  p1: assert final (o1 == {8'(k + 3), k});

  // an array of instances: g[0] for v[1], g[1] for v[0]
  pif g[0:1][0:1]();
  for (genvar i = 0; i < 2; i++)
    for (genvar j = 0; j < 2; j++) assign g[i][j].a = 2 * i + j;
  wire [31:0] w;
  pair v[1:0](g, w);
  p2: assert final (w == 32'h00010203);

  // fails
  p3: assert final (o0 == o1);
endmodule
