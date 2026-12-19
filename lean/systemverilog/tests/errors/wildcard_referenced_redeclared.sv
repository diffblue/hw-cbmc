package p;
  parameter int A = 1;
endpackage
module m;
  import p::*;
  parameter int Q = A;
  parameter int A = 2;
endmodule
