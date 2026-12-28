module main(input clk, input [7:0] a, input [3:0] e, input [2:0] k, input j);

  // Writes to a part-select that is partially out of range only affect the
  // bits that are in range (1800-2017 11.5.1), and do not change the
  // adjacent members.
  typedef struct { logic [7:0] h, v; logic [0:7] w; logic [7:0] l; } s_t;
  s_t s, t, r [0:1];
  struct { logic [7:0] h; s_t i; logic [7:0] l; } n;

  always_comb begin
    s.h = 1; s.v = a; s.w = a; s.l = 2;
    s.v[1 -: 4] = e;       // v[1:0] exist
    s.v[6 +: 4] = e;       // v[7:6] exist
    s.w[6 +: 4] = e;       // w[6:7] exist
    s.w[1 -: 4] = e;       // w[0:1] exist
  end

  always_comb begin
    n.h = 1; n.i.h = 1; n.i.v = a; n.i.w = a; n.i.l = 2; n.l = 2;
    n.i.v[1:-2] = e;
    n.i.w[6:9] = e;
  end

  // variable indices
  always_comb begin
    t.h = 1; t.v = a; t.w = a; t.l = 2;
    t.v[k -: 4] = e;
    t.w[k +: 4] = e;
  end

  always_comb begin
    r[j].h = 1; r[j].v = a; r[j].w = a; r[j].l = 2;
    r[j].v[1 -: 4] = e;
  end

  p0: assert property (@(posedge clk) s.h == 1 && s.l == 2);
  p1: assert property (@(posedge clk) s.v == {e[1:0], a[5:2], e[3:2]});
  p2: assert property (@(posedge clk) s.w == {e[1:0], a[5:2], e[3:2]});
  p3: assert property (@(posedge clk)
    n.h == 1 && n.i.h == 1 && n.i.l == 2 && n.l == 2);
  p4: assert property (@(posedge clk) n.i.v == {a[7:2], e[3:2]});
  p5: assert property (@(posedge clk) n.i.w == {a[7:2], e[3:2]});
  p6: assert property (@(posedge clk) t.h == 1 && t.l == 2);
  p7: assert property (@(posedge clk) k == 1 |-> t.v == {a[7:2], e[3:2]});
  p8: assert property (@(posedge clk) k == 3 |-> t.v == {a[7:4], e});
  p9: assert property (@(posedge clk) k == 6 |-> t.w == {a[7:2], e[3:2]});
  p10: assert property (@(posedge clk)
    r[j].h == 1 && r[j].v == {a[7:2], e[3:2]} && r[j].l == 2);

  // These do not hold, since the writes are not lost.
  p11: assert property (@(posedge clk) s.v[5:0] == a[5:0]);
  p12: assert property (@(posedge clk) k == 1 |-> t.v == a);

endmodule
