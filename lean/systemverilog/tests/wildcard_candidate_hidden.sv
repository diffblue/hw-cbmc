// 26.3: a local declaration hides an unreferenced wildcard candidate; an
// explicit import of the same declaration is no conflict.
package p;
  parameter int A = 1;
  parameter int B = 2;
  typedef logic [3:0] t;
endpackage
module m;
  import p::*;
  parameter int A = 5;
  import p::t;
  import p::t;
  t x;
  initial x = A + B;
endmodule
