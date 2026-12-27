// Arrays of module and interface instances (23.3.2, 23.3.3, 25.3):
// connections with the bit length of the port, split connections, an
// unpacked array connected element by element (23.3.3.5), references to
// the elements of arrays of interface instances (also with a modport),
// hierarchical references to elements of arrays of instances.
interface ifc;
  logic [7:0] v;
  modport rd(input v);
endinterface

module user(ifc.rd bus, output [7:0] o);
  assign o = bus.v;
endmodule

module child(output o, input i[5]);
  assign o = i[0] ^ i[1] ^ i[2] ^ i[3] ^ i[4];
endmodule

module sub(input [1:0] a, input en, output [1:0] q);
  assign q = en ? a : 2'b00;
endmodule

module top;
  logic o[2][3];
  logic i[2][3][5];
  child c[2][3](o, i);
  wire [5:0] a;
  wire [1:0] q2, q1, q0;
  sub s[2:0](.a, .en(1'b1), .q({q2, q1, q0}));
  ifc f[1:0]();
  assign f[1].v = 8'h77;
  assign f[0].v = 8'h66;
  wire [7:0] u1, u0;
  user u(f[1].rd, u1);
  user v(.bus(f[0]), .o(u0));
  wire [15:0] uu;
  user us[1:0](f[0], uu);
  initial $display("%b %b %h", s[1].q, c[1][2].o, us[1].bus.v);
endmodule
