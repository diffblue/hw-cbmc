// Arrays of instances in generate loops and in arrays of instances, a
// defparam of an element below them (23.10.1), integer, ascending and
// expression connections split over the elements (23.3.3), and unpacked
// array ports connected element by element (23.3.3.5).
module sub(input [3:0] i, output [3:0] o);
  parameter P = 0;
  assign o = i + P;
endmodule

module pair(input [7:0] i, output [7:0] o);
  sub s[1:0](i, o);
endmodule

module up(input [1:0][7:0] pi, output [7:0] po[2]);
  assign po[0] = pi[0];
  assign po[1] = pi[1];
endmodule

module top;
  wire [3:0] a = 4'd3, b = 4'd4;
  wire [7:0] e;
  // an expression of 8 bits: x[1] gets its bits [7:4]
  sub x[1:0](a * b + 8'd1, e);
  // an ascending range: y[0] gets asc[0:3]
  wire [0:7] asc = 8'b0001_0010;
  wire [7:0] f;
  sub y[0:1](asc, f);
  integer n = 32'h12345678;
  wire [31:0] g;
  sub z[7:0](n, g);
  wire [31:0] h;
  for (genvar k = 0; k < 2; k++) begin : gen
    pair p[1:0](8'(8'h21 * (k + 1)), h[k*16 +: 16]);
  end
  defparam gen[1].p[0].s[1].P = 1;
  wire [1:0][7:0] pk = 16'hA55A;
  wire [7:0] po[3][2];
  up u[3](pk, po);
  p0: assert final (e == 8'h0D);
  p1: assert final (x[1].i == 4'h0 && x[0].i == 4'hD);
  p2: assert final (y[0].i == 4'b0001 && y[1].i == 4'b0010);
  p3: assert final (z[7].i == 4'h1 && z[0].i == 4'h8 && g == 32'h12345678);
  p4: assert final (gen[1].p[0].s[1].o == 4'h5 && gen[1].p[1].s[1].o == 4'h4);
  p5: assert final (h == 32'h4252_2121);
  p6: assert final (po[2][1] == 8'hA5 && po[0][0] == 8'h5A);
  initial #1 begin
    $display("e=%h f=%h g=%h h=%h", e, f, g, h);
    $display("gen[1].p[0].s[1].P=%0d gen[1].p[0].s[0].P=%0d", gen[1].p[0].s[1].P, gen[1].p[0].s[0].P);
    $display("po[1]: %h %h", po[1][0], po[1][1]);
  end
endmodule
