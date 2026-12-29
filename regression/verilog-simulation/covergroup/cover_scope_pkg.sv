// Covergroup types are scoped (19.3; 3.13, 26.3): 'p::cg', 'q::cg' and
// the 'cg' of the module are three types with different sample
// functions and coverpoints; each handle constructs and samples its own
// type, and each type is reported with its instances.
package p;
  covergroup cg with function sample(bit x); coverpoint x; endgroup
endpackage

package q;
  covergroup cg with function sample(bit [2:0] z); coverpoint z; endgroup
endpackage

module top;
  covergroup cg with function sample(bit [1:0] y); coverpoint y; endgroup
  p::cg a = new;
  cg b = new;
  q::cg c = new;
  initial begin
    a.sample(1);
    b.sample(3);
    c.sample(5);
    c.sample(6);
    c.sample(7);
    // 1 of 2, 1 of 4 and 3 of 8 bins
    $display("%0.1f %0.1f %0.1f", a.get_inst_coverage(), b.get_inst_coverage(),
             c.get_inst_coverage());
    $display("%0.1f %0.1f %0.1f", p::cg::get_coverage(), cg::get_coverage(),
             q::cg::get_coverage());
  end
endmodule
