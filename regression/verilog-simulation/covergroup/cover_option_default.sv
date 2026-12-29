// Covergroups: an option set at the covergroup level is the default of
// the coverpoints and crosses, which can overwrite it (19.7).  A later
// assignment to the option of the covergroup changes the coverpoints that
// follow the default, but not one that sets the option in its declaration
// or whose option was assigned another value.
module top;
  bit a, b, d;
  covergroup cg;
    ca: coverpoint a { option.at_least = 1; }  // own value
    cb: coverpoint b;                          // follows the default
    cd: coverpoint d;                          // assigned below
  endgroup
  cg c = new;
  initial begin
    c.cd.option.at_least = 3;
    c.option.at_least = 2;
    // at_least: ca 1, cb 2, cd 3
    a = 1; b = 1; d = 1; c.sample();
    // ca: auto[1] has 1 hit, covered: 1/2; cb: 1 hit, not covered: 0/2;
    // cd: 1 hit, not covered: 0/2
    $display("%0.1f %0.1f %0.1f", c.ca.get_inst_coverage(), c.cb.get_inst_coverage(), c.cd.get_inst_coverage());
    c.sample();
    // ca 1/2, cb: 2 hits, covered: 1/2; cd: 2 hits, not covered: 0/2
    $display("%0.1f %0.1f %0.1f", c.ca.get_inst_coverage(), c.cb.get_inst_coverage(), c.cd.get_inst_coverage());
    c.sample();
    // cd: 3 hits, covered: 1/2
    $display("%0.1f %0.1f %0.1f", c.ca.get_inst_coverage(), c.cb.get_inst_coverage(), c.cd.get_inst_coverage());
  end
endmodule
