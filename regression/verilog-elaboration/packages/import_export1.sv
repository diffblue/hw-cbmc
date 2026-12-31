package inner;
  parameter P = 5;
endpackage

package outer;
  import inner::*;
  export inner::*;
  parameter Q = P + 1;
endpackage

module main;
  import outer::*;

  p0: assert final (P == 5);
  p1: assert final (Q == 6);
  p2: assert final (outer::P == 5);
endmodule
