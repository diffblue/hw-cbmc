module main(input [7:0] a);

  // Per 1800-2017 7.4.6 and 11.5.1, writes to elements and bits that do not
  // exist have no effect. In particular, they do not change the member or
  // element next to the one that is written to.
  typedef struct { logic [7:0] f, g; } inner_t;
  struct {
    logic [7:0] h;
    inner_t r [0:1];
    logic [7:0] v;
    logic [7:0] l;
  } s;
  logic [7:0] x [0:1][0:1];

  always_comb begin
    s.h = 1;
    s.v = 0;
    s.l = 2;
    x[1][0] = 3;
    x[1][1] = 3;
    for(int i = 0; i < 4; i++) begin
      s.r[i].f = a;
      s.r[i].g = 4;
      x[0][i] = a;
    end
    for(int i = 6; i < 10; i++)
      s.v[i] = 1;
  end

  p0: assert final (s.h == 1 && s.l == 2);
  p1: assert final (s.r[0].f == a && s.r[1].f == a);
  p2: assert final (s.r[0].g == 4 && s.r[1].g == 4);
  p3: assert final (s.v == 8'hc0);
  p4: assert final (x[0][1] == a && x[1][0] == 3 && x[1][1] == 3);

endmodule
