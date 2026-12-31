parameter Z = 10;

package pkg1;
  parameter X = 1, Y = 1, Z = 1;
  function automatic int f(int x);
    return 1;
  endfunction
endpackage

package pkg2;
  parameter X = 2, Y = 2, Z = 2;
  function automatic int f(int x);
    return X;
  endfunction
endpackage

module main;
  import pkg2::*;
  import pkg1::Y;

  // the packages and the compilation unit declare the same names
  p0: assert final (X == 2);
  p1: assert final (Y == 1);
  p2: assert final (Z == 2);
  p3: assert final (f(0) == 2);
endmodule
