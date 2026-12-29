// a checker instantiation in a bind directive (a package-scoped checker
// name, A.4.1.4): checkers are not supported
package pk; endpackage
module leaf; endmodule
module top;
  leaf u();
endmodule

bind leaf pk::chk c();
