// Covergroups (19.6): crosses, automatic cross bins and bins selections.
module top;
  logic [1:0] a, b;
  bit c;

  covergroup cg with function sample();
    ca : coverpoint a { bins a0 = {0}; bins a1 = {1}; bins hi = {[2:3]}; }
    cb : coverpoint b { bins lo = {[0:1]}; bins b2 = {2}; bins b3 = {3}; }
    // 3 x 3 = 9 automatic cross bins
    ab : cross ca, cb;
    // user-defined bins (19.6.1):
    //   first = <a0,lo> <a0,b2> <a0,b3> (the bins of ca with the value 0)
    //   diag  = <a1,lo> (binsof(ca.a1) and the bins of cb with 0 or 1)
    //   ig    = <hi,b3>: ignored
    // the other cross products are automatic cross bins:
    //   <a1,b2> <a1,b3> <hi,lo> <hi,b2>: 4.  Bins: 2 + 4 = 6.
    sel : cross ca, cb {
      bins first = binsof(ca) intersect {0};
      bins diag = binsof(ca.a1) && binsof(cb) intersect {[0:1]};
      ignore_bins ig = binsof(ca.hi) && binsof(cb.b3);
    }
    // !, || and parentheses: all = every product that is not <a0,*>, or
    // has b3: 9 - 3 + 1 = 7 products in one bin; automatic: <a0,lo>, <a0,b2>.
    neg : cross ca, cb {
      bins most = !binsof(ca.a0) || (binsof(cb.b3));
    }
    // a cross with a variable: an implicit coverpoint c with 2 automatic
    // bins (19.6); 3 x 2 = 6 automatic cross bins.
    ac : cross ca, c;
  endgroup

  cg g = new;
  int cov, tot;
  real r;

  task show(string what);
    $display("%s: %0.2f%%", what, g.get_inst_coverage());
    r = g.ab.get_inst_coverage(cov, tot);  $display("  ab:  %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.sel.get_inst_coverage(cov, tot); $display("  sel: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.neg.get_inst_coverage(cov, tot); $display("  neg: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.ac.get_inst_coverage(cov, tot);  $display("  ac:  %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.c.get_inst_coverage(cov, tot);   $display("  c:   %0.2f%% (%0d/%0d)", r, cov, tot);
  endtask

  initial begin
    a = 0; b = 0; c = 0; g.sample();
    // ca 1/3, cb 1/3, c 1/2; ab <a0,lo> 1/9; sel first 1/6; neg <a0,lo> 1/3;
    // ac <a0,0> 1/6.  Items: ca, cb, ab, sel, neg, c, ac:
    // (33.33 + 33.33 + 11.11 + 16.67 + 33.33 + 50 + 16.67)/7 = 27.78
    show("1");
    a = 1; b = 1; c = 1; g.sample();
    // ca 2/3, cb 1/3, c 2/2; ab <a1,lo> 2/9; sel diag 2/6; neg most 2/3;
    // ac <a1,1> 2/6: (66.67+33.33+22.22+33.33+66.67+100+33.33)/7 = 50.79
    show("2");
    a = 3; b = 3; c = 1; g.sample();
    // ca 3/3, cb 2/3; ab <hi,b3> 3/9; sel: <hi,b3> is ignored: 2/6;
    // neg most (again) 2/3; ac <hi,1> 3/6:
    // (100+66.67+33.33+33.33+66.67+100+50)/7 = 64.29
    show("3");
    a = 2; b = 2; c = 0; g.sample();
    // cb 3/3; ab <hi,b2> 4/9; sel <hi,b2> 3/6; neg most 2/3; ac <hi,0> 4/6:
    // (100+100+44.44+50+66.67+100+66.67)/7 = 75.40
    show("4");
  end
endmodule
