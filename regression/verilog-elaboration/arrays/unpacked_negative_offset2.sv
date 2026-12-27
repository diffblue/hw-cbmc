module main(input [7:0] d0, d1, d2, d3, input signed [1:0] a);

  // Elements with constant indices, slices, assignment and equality of
  // entire arrays, for ranges with negative indices.
  reg [7:0] t [-2:1];  // ascending
  reg [7:0] u [1:-2];  // descending
  reg [7:0] v [-1:0];  // ascending, a slice of t
  reg [7:0] w [0:-1];  // descending, a slice of u
  reg [7:0] x [-2:1];  // a copy of t

  always @* begin
    t[-2] = d0;
    t[-1] = d1;
    t[0] = d2;
    t[1] = d3;
    u[-2] = d0;
    u[-1] = d1;
    u[0] = d2;
    u[1] = d3;
    v = t[-1:0];
    w = u[0:-1];
    x = t;
  end

  // constant indices
  p0: assert final (t[-2] == d0 && t[-1] == d1 && t[0] == d2 && t[1] == d3);
  p1: assert final (u[-2] == d0 && u[-1] == d1 && u[0] == d2 && u[1] == d3);

  // variable index
  p2: assert final (t[a] == (a == -2 ? d0 : a == -1 ? d1 : a == 0 ? d2 : d3));
  p3: assert final (u[a] == (a == -2 ? d0 : a == -1 ? d1 : a == 0 ? d2 : d3));

  // slices
  p4: assert final (v[-1] == d1 && v[0] == d2);
  p5: assert final (w[0] == d2 && w[-1] == d1);

  // assignment and equality of entire arrays
  p6: assert final (x == t && x[0] == d2 && x[1] == d3);

  // distinct elements: refuted
  p7: assert final (t[0] == t[-2]);

endmodule
