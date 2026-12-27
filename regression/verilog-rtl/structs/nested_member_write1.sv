module main(input [7:0] a);

  // Writes to a member of a struct that is a member of a struct.
  typedef struct { logic [7:0] f, g; } inner_t;
  struct { inner_t i; logic [7:0] h; } s;

  always_comb begin
    s.i.g = a;
    s.h = 0;
    s.i.f[0] = a[0];
    s.i.f[1] = a[1];
    s.i.f[2] = a[2];
    s.i.f[3] = a[3];
  end

  p0: assert final (s.i.g == a);

endmodule
