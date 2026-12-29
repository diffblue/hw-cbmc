// Covergroups of one name in a package and in a module are different
// types (19.3, 3.13, 26.3): a handle of one cannot be assigned to a
// handle of the other.
package p;
  covergroup cg; endgroup
endpackage
module m;
  covergroup cg; endgroup
  p::cg a = new;
  cg b;
  initial b = a;
endmodule
