module main(input [7:0] a);

  // Writes to the members of the elements of an array of structs that is a
  // member of a struct.
  typedef struct { logic [7:0] f, g; } inner_t;
  struct { inner_t r [0:1]; logic [7:0] h; } s;

  always_comb begin
    s.h = 0;
    s.r[0].f = a;
    s.r[0].g = a;
    s.r[1].f = a;
    s.r[1].g = a;
  end

  p0: assert final (s.r[0].f == a);

endmodule
