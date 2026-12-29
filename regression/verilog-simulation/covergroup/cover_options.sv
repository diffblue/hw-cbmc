// Covergroups (19.7, 19.8, 19.11): options, weights, at_least, the
// coverage of instances and of the type, guards, start and stop.
module top;
  logic [1:0] a, b;
  bit en;

  covergroup cg (int lim, ref logic [1:0] r) with function sample();
    option.at_least = 2;          // the default of the coverpoints and crosses
    option.weight = 1;
    // bins lo = {0..lim}, hi = the others
    ca : coverpoint a iff (en) {
      bins lo = {[0:lim]};
      bins hi = {[lim+1:$]};
      option.weight = 3;
    }
    // r is a ref argument: the variable that each instance samples
    cr : coverpoint r {
      bins zero = {0} iff (en);   // a guard of a bin
      bins nz = {[1:3]};
      option.at_least = 1;
    }
  endgroup

  cg g1 = new(0, a);    // lo = {0}, hi = {1,2,3}; samples a
  cg g2 = new(2, b);    // lo = {0,1,2}, hi = {3}; samples b
  int cov, tot;
  real r;

  task show(string what);
    $display("%s", what);
    r = g1.get_inst_coverage(cov, tot);    $display("  g1: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g2.get_inst_coverage(cov, tot);    $display("  g2: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g1.ca.get_inst_coverage(cov, tot); $display("  g1.ca: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g1.cr.get_inst_coverage(cov, tot); $display("  g1.cr: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = cg::get_coverage(cov, tot);        $display("  type: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g2.ca.get_coverage(cov, tot);      $display("  type ca: %0.2f%% (%0d/%0d)", r, cov, tot);
    $display("  all: %0.2f%%", $get_coverage());
  endtask

  initial begin
    $display("%0d %0d %0d %0d", g1.option.at_least, g1.ca.option.at_least,
             g1.cr.option.at_least, g1.ca.option.weight);   // 2 2 1 3
    $display("%0d %0d %s", cg::type_option.weight, g1.option.goal, g1.option.name);
    a = 0; b = 0; en = 0;
    g1.sample(); g2.sample();
    // en = 0: ca is not sampled (guard); cr.zero is not hit (guard of the
    // bin): nothing is covered.
    show("guards off");
    en = 1; a = 0; b = 3;
    g1.sample(); g2.sample();
    // g1: ca.lo 1 hit (at_least 2: not covered); cr = a = 0: zero 1 hit,
    // covered (at_least 1): ca 0/2, cr 1/2 -> (3*0 + 1*50)/4 = 12.5
    // g2: ca.lo 1 hit; cr = b = 3: nz covered: 12.5
    // type: (12.5 + 12.5)/2 = 12.5 (2/8); type ca: 0
    show("one sample");
    g1.sample(); g2.sample();
    // g1: ca.lo 2 hits: covered: ca 1/2, cr 1/2 -> (3*50 + 50)/4 = 50
    // g2: the same numbers: 50; type 50 (4/8); type ca: (3*50 + 3*50)/6 = 50
    show("two samples");
    g1.ca.stop();                 // ca of g1 is not sampled any more
    g2.stop();                    // g2 is not sampled any more
    a = 3; b = 0;
    g1.sample(); g1.sample(); g2.sample(); g2.sample();
    // g1: ca unchanged 1/2; cr = a = 3: nz covered: 2/2 -> (3*50 + 100)/4 = 62.5
    // g2: unchanged 50; type: (62.5 + 50)/2 = 56.25 (5/8)
    show("stopped");
    g1.ca.start(); g2.start();
    g1.sample(); g1.sample(); g2.sample();
    // g1: ca.hi 2 hits: 2/2 -> 100
    // g2: ca: a is 3 = hi, 1 hit (not covered); cr = b = 0: zero covered:
    //     ca 1/2, cr 2/2 -> (3*50 + 100)/4 = 62.5; type: 81.25 (7/8)
    show("started");
    // the weights of the instances (19.11.3): (3*100 + 1*62.5)/4 = 90.63;
    // type ca: the weights of ca in the instances, (3*100 + 3*50)/6 = 75
    g1.option.weight = 3;
    show("weight");
    // at_least of g2 assigned through the handle: also set for all its
    // coverpoints (19.7 says this for the options of the covergroup
    // definition; it is taken for a procedural assignment too)
    g2.option.at_least = 1;
    // g2: ca.hi (1 hit) is now covered: 100; type: (3*100 + 100)/4 = 100
    show("at_least");
    g2.set_inst_name("second");
    $display("%s %0d %0d", g2.option.name, g2.ca.option.at_least, g2.cr.option.at_least);
  end
endmodule
