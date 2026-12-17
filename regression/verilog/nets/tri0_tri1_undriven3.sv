module main(input clk, input [7:0] a);

  // The bits of tri0 and tri1 nets that have no driver read their pull
  // value 0 / 1 (1800-2017 6.6.5), with several slices that are driven,
  // and for nets that are not plain vectors.
  tri0 [7:0] v0;
  tri1 [7:0] v1;
  tri1 [0:7] v2;      // ascending range
  tri0 signed [3:0] v3;
  tri1 [1:0][3:0] v4; // packed array
  tri0 v5 [1:0];      // unpacked array
  tri1 [3:0] v6 [1:0];
  tri1 struct packed { logic x; logic [1:0] y; } v7;

  assign v0[2:1] = a[2:1];
  assign v0[6] = a[6];
  assign v1[7:4] = a[7:4];
  assign v2[0] = a[0]; // the most significant bit
  assign v2[5 +: 2] = a[1:0];
  assign v4[1][0] = a[0];
  assign v5[1] = a[1];
  assign v6[0][2:1] = a[2:1];
  assign v7.y[0] = a[0];

  p0: assert property (@(posedge clk)
    v0 == {1'b0, a[6], 3'b000, a[2:1], 1'b0});
  p1: assert property (@(posedge clk) v1 == {a[7:4], 4'b1111});
  p2: assert property (@(posedge clk) v2 == {a[0], 4'b1111, a[1:0], 1'b1});
  p3: assert property (@(posedge clk) v3 == 0);
  p4: assert property (@(posedge clk) v4 == {3'b111, a[0], 4'b1111});
  p5: assert property (@(posedge clk) v5[0] == 0 && v5[1] == a[1]);
  p6: assert property (@(posedge clk)
    v6[1] == 4'b1111 && v6[0] == {1'b1, a[2:1], 1'b1});
  p7: assert property (@(posedge clk) v7 == {2'b11, a[0]});

  // the bits that are driven are not pulled
  p8: assert property (@(posedge clk) v0[6] == 0);
  p9: assert property (@(posedge clk) v6[0] == 4'b1111);

endmodule
