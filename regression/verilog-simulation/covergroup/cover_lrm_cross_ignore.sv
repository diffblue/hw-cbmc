// Covergroups: the example of 19.6.2 (excluded cross products).
module top;
  bit [2:0] a, b;

  // 19.6.2: the cross products with a = 1, 2, 3 or 5 are excluded from
  // coverage, also from the other bins of the cross: 8 x 8 products, 32
  // are ignored; five has the 8 products with a = 5, all ignored, so it
  // does not count; low has the products with a = 0 ... 3, of which
  // those with a = 0 are left.  The bins: low and the 24 automatic bins
  // with a = 4, 6, 7.
  covergroup yy with function sample();
    cross a, b
    {
      ignore_bins ignore = binsof(a) intersect { 5, [1:3] };
      bins five = binsof(a) intersect { 5 };
      bins low = binsof(a) intersect { [0:3] };
    }
  endgroup

  yy g = new;
  int covered, total;
  real r;

  initial begin
    a = 5; b = 0; g.sample();         // ignored: not a hit of five
    a = 2; b = 0; g.sample();         // ignored: not a hit of low
    a = 0; b = 7; g.sample();         // low
    a = 6; b = 1; g.sample();         // <auto[6],auto[1]>
    r = g.get_inst_coverage(covered, total);
    // a 4/8, b 3/8, the cross: low and <auto[6],auto[1]> of 1 + 24 bins:
    // (50 + 37.5 + 8)/3 = 31.83
    $display("%0.2f %0d/%0d", r, covered, total);
  end
endmodule
