// Covergroup types are scoped (19.3; 3.13, 23.9, 26.3): a covergroup is
// visible in the scope that declares it, and a package, class or other
// covergroup of the same name elsewhere is not affected.

// the package 'stats' and the covergroup 'stats' of the module 'a'
package stats;
  int total = 3;
endpackage

// a class of the compilation unit with the name of covergroups of modules
class cg;
  static function int f(); return 1; endfunction
endclass

package p;
  covergroup cg with function sample(bit x);
    cx : coverpoint x;
  endgroup
endpackage

module a;
  bit v;
  covergroup stats;
    coverpoint v;
  endgroup
  // the covergroup 'cg' of the module hides the class 'cg' (3.13)
  covergroup cg with function sample(bit [1:0] y, bit z);
    cy : coverpoint y;
  endgroup
  cg c = new;
  stats s = new;
  initial begin
    cg::type_option.weight = 2;
    cg::cy::type_option.weight = 3;
    c.sample(2'd1, 1'b0);
  end
endmodule

module b;
  // the same name, another type
  covergroup cg with function sample(bit [2:0] w);
    coverpoint w;
  endgroup
  cg c = new;
  p::cg d = new;
  int t, k;
  initial begin
    t = stats::total;
    c.sample(3'd5);
    d.sample(1'b1);
    p::cg::type_option.weight = 4;
    p::cg::cx::type_option.weight = 5;
  end
endmodule

module top;
  a i_a();
  b i_b();
  int k;
  initial begin
    // the class of the compilation unit, not a covergroup
    k = cg::f();
    // the sample functions of the types of the instances (23.6)
    i_a.c.sample(2'd3, 1'b1);
    i_b.c.sample(3'd7);
  end
endmodule
