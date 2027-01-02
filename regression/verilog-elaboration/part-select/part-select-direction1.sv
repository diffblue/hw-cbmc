// The order of the indices of a part-select is the one in the declaration.
module sub(a, q);
  input [0:7] a;
  output [7:0] q;
  assign q[7:4] = a[0:3];
  assign q[3:0] = a[4:7];
endmodule

module main(input [0:7] a, input [7:0] d);
  typedef logic [0:7] ascending_t;
  typedef struct packed { logic [0:3] x; logic [3:0] y; } struct_t;

  wire [7:0] q;
  sub s(a, q);

  ascending_t t;
  assign t = a;

  struct_t u;
  assign u = a;

  logic [0:3][7:0] m;
  assign m = {d, a, d, a};

  logic [3:0] n;
  assign n[3:0] = d[3:0];

  function [0:3] upper(input [0:7] x);
    upper = x[0:3];
  endfunction

  p0: assert final (q == a);
  p1: assert final (t[0:3] == a[0:3] && u.x[0:3] == a[0:3]);
  p2: assert final (u.y[3:0] == a[4:7] && u[7:4] == a[0:3]);
  p3: assert final (m[0:1] == {d, a} && m[2][7:4] == d[7:4]);
  p4: assert final (upper(a) == a[0:3]);

  // one bit, in either direction
  p5: assert final (a[2:2] == a[2] && d[2:2] == d[2]);

  generate
    genvar i;
    for(i = 0; i < 2; i = i + 1) begin
      p6: assert final (a[i*4:i*4+3] == q[7-i*4:4-i*4]);
    end

    // not elaborated
    if(0)
      wire [3:0] w = a[3:0];
  endgenerate
endmodule
