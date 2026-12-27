// 26.6: export of imported declarations.
package a;
  typedef logic [3:0] nib_t;
  parameter int W = 4;
  function automatic int twice(int x); return 2 * x; endfunction
endpackage
package b;
  import a::nib_t;
  export a::nib_t;
  typedef logic [7:0] byte_t;
endpackage
package c;
  import a::*;
  export a::*;
  localparam int V = W + 1;
endpackage
package d;
  import b::*;
  import c::*;
  export *::*;
endpackage
module m;
  import d::*;
  nib_t n;
  byte_t y;
  int k;
  initial begin
    n = 4'd3;
    y = 8'd5;
    k = twice(V);
  end
endmodule
