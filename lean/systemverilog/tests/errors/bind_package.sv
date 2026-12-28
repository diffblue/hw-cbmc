// a bind directive is not a package item (A.1.11)
module chk; endmodule
module leaf; endmodule
package pk;
  bind leaf chk c();
endpackage
