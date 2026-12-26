module main(input [0:7] a, input [1:0] s);

  // An increasing range: a[0] is the most significant bit.
  // The index is a two-bit variable.
  wire [1:0] x = a[s +: 2];
  wire [1:0] y = a[s -: 2];

  logic [0:7] v;

  always_comb begin
    v = 8'b0;
    v[s +: 2] = 2'b11;
  end

  p0: assert final (s != 1 || x == {a[1], a[2]});
  p1: assert final (s != 3 || x == {a[3], a[4]});
  p2: assert final (s != 1 || y == {a[0], a[1]});
  p3: assert final (s != 3 || y == {a[2], a[3]});
  p4: assert final (s != 1 || v == 8'b0110_0000);
  p5: assert final (s != 3 || v == 8'b0001_1000);

endmodule
