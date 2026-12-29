// Covergroups (19.11): $get_coverage returns 100.0 for a design that has
// no covergroup instances, and for one in which all covergroups have
// the weight 0; the coverage of a type without instances is 0.0 (a zero
// denominator, with a weight that is not zero).
module top;
  bit [1:0] a;
  covergroup cg; coverpoint a; endgroup
  cg g;
  int covered, total;
  real r;
  initial begin
    $display("%0.1f", $get_coverage());           // 100.0
    r = cg::get_coverage(covered, total);
    $display("%0.1f %0d/%0d", r, covered, total); // 0.0 0/0
    g = new;
    $display("%0.1f", $get_coverage());           // 0.0: 0 of 4 bins
    cg::type_option.weight = 0;
    $display("%0.1f", $get_coverage());           // 100.0
  end
endmodule
