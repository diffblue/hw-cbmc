// Arrays of module and interface instances (23.3.2, 23.3.3, 25.3): each
// element is an instance of its own, named n[i] or n[i][j]; a connection
// with the bit length of the port goes to every element, one with the
// bit length of the port times the number of elements is split (the
// leftmost bits go to the element with the left index), and an unpacked
// array with the dimensions of the array of instances is connected
// element by element (23.3.3.5).
module sub(input [1:0] a, input en, output [1:0] q, inout [1:0] w);
  parameter P = 0;
  assign q = en ? a + P[1:0] : 2'b00;
  assign w = en ? ~a : 2'bzz;
  initial #1 $display("%m: a=%b P=%0d", a, P);
endmodule

module xor5(output o, input i[5]);
  assign o = i[0] ^ i[1] ^ i[2] ^ i[3] ^ i[4];
endmodule

module leaf(input [3:0] x, output [3:0] y);
  assign y = ~x;
endmodule

interface ifc;
  logic [7:0] v;
endinterface

module user(ifc bus, output [7:0] o);
  assign o = bus.v + 1;
endmodule

module top;
  // split inputs, outputs into a concatenation, inout, .name, .*
  wire [5:0] a = 6'b10_01_11;
  wire en = 1'b1;
  wire [1:0] q2, q1, q0;
  wire [5:0] w;
  sub s[2:0](.a, .en, .q({q2, q1, q0}), .w);
  defparam s[1].P = 1;
  // ascending range, positional connections, the same 1-bit enable
  wire [3:0] q;
  wire [0:3] a2 = 4'b0110;
  wire [3:0] w2;
  sub t[0:1](a2, en, q, w2);
  // [size] dimensions, two dimensions, unpacked connections
  wire o[2][3];
  wire i[2][3][5];
  for (genvar m = 0; m < 2; m++)
    for (genvar n = 0; n < 3; n++)
      for (genvar k = 0; k < 5; k++)
        assign i[m][n][k] = ((m * 7 + n * 3 + k) % 3) == 0;
  xor5 c[2][3](o, i);
  wire [23:0] xs = 24'h123456;
  wire [23:0] ys;
  if (1) begin : blk
    leaf b[1:0][0:2](.x(xs), .y(ys));
  end
  // an expression connected to an input is split too
  wire [7:0] e;
  leaf x[1:0](8'h3C + 8'h01, e);
  // arrays of interface instances
  ifc f[2]();
  assign f[0].v = 8'd10;
  assign f[1].v = 8'd20;
  wire [7:0] u1;
  wire [15:0] uu;
  user u(f[1], u1);
  user us[1:0](.bus(f[0]), .o(uu));

  p0: assert final (q2 == 2'b10 && q1 == 2'b10 && q0 == 2'b11);
  p1: assert final (w == ~a);
  p2: assert final (q == 4'b0110 && t[0].a == 2'b01 && t[1].a == 2'b10);
  p3: assert final (o[1][2] == (i[1][2][0] ^ i[1][2][1] ^ i[1][2][2] ^ i[1][2][3] ^ i[1][2][4]));
  p4: assert final (ys == ~xs && blk.b[1][0].x == 4'h1 && blk.b[0][2].y == ~4'h6);
  p5: assert final (e == ~8'h3D && x[1].x == 4'h3);
  p6: assert final (u1 == 21 && uu == {8'd11, 8'd11} && f[1].v == 20);
  p7: assert final (s[1].P == 1 && s[2].P == 0);

  initial #2 begin
    $display("q=%b%b%b w=%b q=%b", q2, q1, q0, w, q);
    $display("o=%b%b%b %b%b%b", o[0][0], o[0][1], o[0][2], o[1][0], o[1][1], o[1][2]);
    $display("ys=%h b[1][2].x=%h e=%h", ys, blk.b[1][2].x, e);
    $display("u1=%0d uu=%h", u1, uu);
  end
endmodule
