// Arrays of module and interface instances (23.3.2, 23.3.3): the elements
// are flattened as n[i] and n[i][j]; connections with the bit length of
// the port go to every element, wider ones are split (the leftmost bits
// to the element with the left index), unpacked arrays with the
// dimensions of the array are connected element by element (23.3.3.5);
// a defparam of an element (23.10.1); hierarchical references to
// elements.
module add(input logic [1:0] x, y, output logic [1:0] s);
  parameter P = 0;
  assign s = x + y + P[1:0];
endmodule

module leaf(input logic [3:0] x, output logic [3:0] y);
  assign y = ~x;
endmodule

interface ifc;
  logic [3:0] v;
endinterface

module user(ifc bus, output logic [3:0] o);
  assign o = bus.v;
endmodule

module main(input logic [5:0] a, b, input logic [23:0] cs);
  logic [5:0] s;
  add u[2:0](.x(a), .y(b), .s);
  defparam u[1].P = 1;

  logic [3:0] c[2][3], d[2][3];
  for (genvar i = 0; i < 2; i++)
    for (genvar j = 0; j < 3; j++) begin
      assign c[i][j] = cs[(i * 3 + j) * 4 +: 4];
      p_d: assert final (d[i][j] == ~c[i][j]);
    end
  leaf l[2][3](c, d);

  ifc f[0:1]();
  assign f[0].v = a[3:0];
  assign f[1].v = b[3:0];
  logic [7:0] e;
  user us[1:0](f[1], e);

  wire [1:0] s2 = a[5:4] + b[5:4];
  wire [1:0] s1 = a[3:2] + b[3:2] + 2'd1;
  wire [1:0] s0 = a[1:0] + b[1:0];

  p0: assert final (s == {s2, s1, s0});
  p1: assert final (e == {b[3:0], b[3:0]});
  p2: assert final (l[1][2].y == ~cs[23:20]);
  p3: assert final (u[2].s == s2 && u[1].s == s1 && f[0].v == a[3:0]);
endmodule
