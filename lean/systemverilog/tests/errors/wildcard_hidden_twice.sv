package p;
  parameter int A = 1;
endpackage
module m;
  import p::*;
  parameter int A = 2;
  parameter int A = 3;
endmodule
