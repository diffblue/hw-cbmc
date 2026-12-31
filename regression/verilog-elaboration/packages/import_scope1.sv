package my_pkg;
  parameter P = 3;
  int v;
  typedef enum { A, B } my_enum;
  function automatic int f(int x);
    return x + 1;
  endfunction
endpackage

package other_pkg;
  parameter Q = 4;
endpackage

module main;
  import my_pkg::*;
  import other_pkg::Q;

  wire [7:0] w;

  // the names are shown with the package that declares them
  p0: assert final (P == 3);
  p1: assert final (Q == 4);
  p2: assert final (v == v);
  p3: assert final (B == 1);
  p4: assert final (f(1) == 2);
  p5: assert final (w[P:0] == w[P:0]);
endmodule
