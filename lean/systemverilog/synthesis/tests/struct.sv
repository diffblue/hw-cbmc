// Packed structures are vectors; unpacked structures and arrays are
// flattened into one signal per member or element.
typedef struct packed { logic [3:0] hi; logic [3:0] lo; } pair_t;
typedef struct { logic [3:0] a; logic b; } rec_t;
module struct_m(input pair_t p, input logic [3:0] x, output logic [3:0] y, output logic z);
  rec_t r;
  always_comb begin
    r.a = p.hi ^ p.lo;
    r.b = ^x;
  end
  assign y = r.a;
  assign z = r.b;
endmodule
