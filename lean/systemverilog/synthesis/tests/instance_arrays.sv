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

module top(input logic [5:0] a, b, input logic [3:0] c[2][3], output logic [5:0] s,
           output logic [3:0] d[2][3], output logic [7:0] e, output logic [3:0] r, t);
  add u[2:0](.x(a), .y(b), .s);
  defparam u[1].P = 1;
  leaf l[2][3](c, d);
  ifc f[0:1]();
  assign f[0].v = a[3:0];
  assign f[1].v = b[3:0];
  user us[1:0](f[1], e);
  assign r = l[1][2].y;
  assign t = u[2].s + f[0].v;
endmodule
