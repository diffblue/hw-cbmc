package a; typedef logic [3:0] nib_t; endpackage
package b;
  import a::*;
  nib_t n;
endpackage
module m;
  import b::*;
  nib_t k;
endmodule
