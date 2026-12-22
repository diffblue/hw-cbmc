// Subroutines are inlined (13.3, 13.4): default argument values
// (13.5.3), binding by name (13.5.4), a ref argument (13.5.2) with a
// default, unpacked structures and arrays as arguments and results, local
// variables with initializers (6.8, 13.4.2) and return (13.4.1).
typedef struct { logic [3:0] lo, hi; } pr_t;
typedef logic [3:0] q_t [0:3];
module subr(input logic [7:0] a, b, output logic [7:0] s1, s2, s3, t,
            output logic [3:0] lo, hi, sm, output logic [3:0] r0, r3);
  logic [7:0] g;
  function automatic pr_t split(input logic [7:0] x);
    return '{lo: x[3:0], hi: x[7:4]};
  endfunction
  function automatic logic [7:0] addk(input logic [7:0] x,
                                      input logic [7:0] k = 8'd3);
    return x + k;
  endfunction
  function automatic logic [3:0] sum(input q_t v);
    logic [3:0] acc = 4'd1;      // initialized on every call
    foreach (v[i]) acc += v[i];
    return acc;
  endfunction
  function automatic q_t rot(input q_t v);
    return '{v[1], v[2], v[3], v[0]};
  endfunction
  task automatic bump(ref logic [7:0] r = g, input logic [7:0] by = 1);
    r = r + by;
  endtask
  q_t q, qr;
  pr_t p;
  assign s1 = addk(a);
  assign s2 = addk(a, b);
  assign s3 = addk(.k(8'd16), .x(b));
  assign p = split(a);
  assign lo = p.lo;
  assign hi = p.hi;
  assign q = '{a[3:0], a[7:4], b[3:0], b[7:4]};
  assign sm = sum(q);
  assign qr = rot(q);
  assign r0 = qr[0];
  assign r3 = qr[3];
  always_comb begin
    g = a;
    bump();                 // g = a + 1
    bump(.by(8'd2));        // g = a + 3
    t = g;
    bump(t, b);             // t = a + 3 + b
  end
endmodule
