// a package is compiled before the scopes that import it (26.3)
module top;
  import P::*;
endmodule

package P;
  parameter my_value = 123;
endpackage
