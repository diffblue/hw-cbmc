package a; int x; endpackage
module m;
  import a::*;
  export a::x;
endmodule
