// Covergroups (19.5.2, 19.5.5, 19.6): ignored transitions, guards of
// transition bins and of the coverpoint, and crosses of transition bins.
module top;
  logic [2:0] v;
  bit en;

  covergroup cg with function sample(bit ok);
    // the bins of cv: up, up2, g, each[6=>7], val (5 bins); the
    // transition 1 => 3 is ignored: it is no hit of 'up', and each[1=>3]
    // is not a bin
    cv : coverpoint v iff (ok) {
      bins up = (0, 1 => 2, 3);
      bins up2 = (1 => 2 => 3);
      ignore_bins ig = (1 => 3);
      bins g = (4 => 5) iff (en);
      bins each[] = (6 => 7), (1 => 3);
      bins val = {5};
    }
    cw : coverpoint v { bins lo = {[0:3]}; bins hi = {[4:7]}; }
    // 5 x 2 = 10 automatic cross bins
    x : cross cv, cw;
  endgroup

  cg g = new;
  int cov, tot;
  real r;

  task automatic run(logic [2:0] vals[$], bit ok);
    foreach (vals[i]) begin v = vals[i]; g.sample(ok); end
  endtask

  task show(string s);
    r = g.cv.get_inst_coverage(cov, tot);
    $write("%s: cv %0d/%0d", s, cov, tot);
    r = g.x.get_inst_coverage(cov, tot);
    $display(" x %0d/%0d", cov, tot);
  endtask

  initial begin
    show("0");                // cv 0/5, x 0/10
    run('{1, 3}, 1);          // 1 => 3 is ignored
    show("1");                // cv 0/5, x 0/10
    run('{0, 3}, 1);          // 3 => 0 is in no bin; 0 => 3: up, and <up,lo>
    show("2");                // cv 1/5, x 1/10
    run('{4, 5}, 1);          // en is 0: g is not hit; 5: val, and <val,hi>
    show("3");                // cv 2/5, x 2/10
    en = 1;
    // the sample with ok = 0 is not a sample of cv (its guard): 4 => 5
    // is complete with the next sample: g, and <g,hi>
    run('{4}, 1); run('{7}, 0); run('{5}, 1);
    show("4");                // cv 3/5, x 3/10
    run('{1, 2, 3}, 1);       // 1 => 2: up; 1 => 2 => 3: up2, and <up2,lo>
    show("5");                // cv 4/5, x 4/10
  end
endmodule
