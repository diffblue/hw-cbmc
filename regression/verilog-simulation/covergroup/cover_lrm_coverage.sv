// Covergroups: the coverage methods and the coverage computation (19.8,
// 19.11, 19.11.1, 19.11.2, 19.11.3).  The bins {[5:4]} have no values
// (the warnings are in cover_lrm_coverage.stderr).
module top;
  int a, b, c, d;
  int covered, total;
  real r;

  // 19.8: cv1.x has 2 bins, cv1.y has 3 bins; cv2.x has 4 bins, cv2.y
  // has 7 bins.
  covergroup cg (int xb, yb, ref int x, y) ;
    coverpoint x {bins xbins[] = { [0:xb] }; }
    coverpoint y {bins ybins[] = { [0:yb] }; }
  endgroup
  cg cv1 = new (1,2,a,b);
  cg cv2 = new (3,6,c,d);

  // 19.11.3: with merged instances, the type gt has the bins b[0], b[1]
  // and b[2]; b[1] is a bin of both instances.
  covergroup gt ( int l, h);
    type_option.merge_instances = 1;
    option.get_inst_coverage = 1;
    coverpoint a { bins b[] = { [l:h] }; }
  endgroup
  gt gv1 = new (0,1);
  gt gv2 = new (1,2);

  // 19.11.1: with merged instances, a bin is covered with the maximum
  // of the at_least values of all instances.
  covergroup ml (int n);
    type_option.merge_instances = 1;
    option.at_least = n;
    coverpoint a { bins z = {0}; }
  endgroup
  ml m1 = new (1);
  ml m2 = new (3);

  // 19.11: zero denominators.  none has no coverpoints; zw has a
  // coverpoint whose weight is 0 and one without bins; nobins has a
  // coverpoint and a cross without bins.
  covergroup none; endgroup
  covergroup zw;
    cz : coverpoint a { option.weight = 0; bins z = {0}; }
    ce : coverpoint a { option.weight = 0; bins e = {[5:4]}; }
  endgroup
  covergroup nobins;
    ce : coverpoint a { bins e = {[5:4]}; }
    cb : coverpoint b { bins lo = {0}; }
    x : cross ce, cb;
  endgroup
  none n1 = new;
  zw z1 = new;
  nobins nb = new;

  task show(string what);
    $display("%s: %0.4f %0d/%0d", what, r, covered, total);
  endtask

  initial begin
    // 19.8: the numbers of bins
    r = cv1.x.get_inst_coverage(covered,total);  show("cv1.x");     // total = 2
    r = cv1.get_inst_coverage(covered,total);    show("cv1");       // total = 5
    r = cg::x::get_coverage(covered,total);      show("cg::x");     // total = 6
    r = cg::get_coverage(covered,total);         show("cg");        // total = 16
    // 19.11.3: a == 0 sampled by gv1, a == 1 by gv1 and gv2: 2 of the 3
    // bins of the type are covered: 66.6667; gv1 100, gv2 50
    a = 0; gv1.sample();
    a = 1; gv1.sample(); gv2.sample();
    r = gt::get_coverage(covered,total);         show("gt");
    r = gv1.get_inst_coverage(covered,total);    show("gv1");
    r = gv2.get_inst_coverage(covered,total);    show("gv2");
    // 19.11.1: 2 hits of z in all: less than the maximum at_least, 3
    a = 0; m1.sample(); m2.sample();
    r = ml::get_coverage(covered,total);         show("ml");        // 0 0/1
    m2.sample();
    r = ml::get_coverage(covered,total);         show("ml");        // 100 1/1
    // 19.11 b), d): no coverpoints, the weight is not zero: 0.0, 0 and 0
    r = n1.get_inst_coverage(covered,total);     show("none");
    r = none::get_coverage(covered,total);       show("none type");
    // 19.11 c): the weight of the covergroup is zero: 100.0
    n1.option.weight = 0;
    r = n1.get_inst_coverage(covered,total);     show("none, weight 0");
    none::type_option.weight = 0;
    r = none::get_coverage(covered,total);       show("none type, weight 0");
    // 19.11: all weights of the items are zero: 0.0; 19.11.1 c): ce has
    // no bins and the weight zero: 100.0; cz has the weight 0: its own
    // coverage is computed as usual (z is covered: 100)
    r = z1.get_inst_coverage(covered,total);     show("zw");
    r = z1.ce.get_inst_coverage(covered,total);  show("zw.ce");
    z1.sample();
    r = z1.cz.get_inst_coverage(covered,total);  show("zw.cz");
    // 19.11.1 b), 19.11.2 b): no bins, the weight is not zero: 0.0; only
    // cb contributes to the covergroup: 0 of 1 bins, then 1 of 1
    r = nb.ce.get_inst_coverage(covered,total);  show("nobins.ce");
    r = nb.x.get_inst_coverage(covered,total);   show("nobins.x");
    r = nobins::x::get_coverage(covered,total);  show("nobins::x");
    r = nb.get_inst_coverage(covered,total);     show("nobins");
    b = 0; nb.sample();
    r = nb.get_inst_coverage(covered,total);     show("nobins");
    // 19.9, 19.11: the covergroups with a zero denominator (none, zw) do
    // not contribute to the overall coverage: cg 0, gt 66.67, ml 100,
    // nobins 100: 66.6667
    $display("$get_coverage: %0.4f", $get_coverage());
  end
endmodule
