// Covergroups: the coverage event and sampling (19.3, 19.7.1, 19.8.1).
module top;
  bit clk;
  bit [1:0] d;
  int n;

  // 19.3: a coverpoint is sampled the instant the clocking event takes
  // place, as if the process that triggers the event called sample():
  // before the processes that wait for the event run.  If the event
  // occurs several times in a time step, it is sampled several times.
  covergroup now @(posedge clk);
    cd : coverpoint d;
  endgroup

  // 19.3, 19.7.1: with the strobe option, the coverpoints are sampled in
  // the Postponed region, once per time slot; the option has no effect
  // on calls of sample().
  covergroup late @(posedge clk);
    type_option.strobe = 1;
    cd : coverpoint d;
  endgroup

  // 19.8.1: the sample method with arguments; an argument designates a
  // coverpoint or a guard.  The cross declares a coverpoint for a.
  covergroup p_cg with function sample(bit a, int x);
    coverpoint x;
    cross x, a;
  endgroup : p_cg

  now c1 = new;
  late c2 = new;
  p_cg cg1 = new;
  int covered, total;
  real r;

  // this process runs after the covergroup is sampled
  always @(posedge clk) d = d + 1;

  function automatic void F(int j);
    bit d;
    d = j[0];
    cg1.sample( d, j );
  endfunction

  task show(string what);
    r = c1.get_inst_coverage(covered, total);
    $write("%s: now %0d/%0d", what, covered, total);
    r = c2.get_inst_coverage(covered, total);
    $display(" late %0d/%0d", covered, total);
  endtask

  initial begin
    // one event: now samples d = 0, late samples d = 1
    #1 clk = 1;
    #1 clk = 0;
    show("1");                      // now 1/4 (0), late 1/4 (1)
    // two events in a time step, d is 1, then 2, then 3: now samples 1
    // and 2, late samples once, 3
    #1 clk = 1; #0 clk = 0; #0 clk = 1;
    #1 clk = 0;
    show("2");                      // now 3/4 (0, 1, 2), late 2/4 (1, 3)
    // sample() samples at once, also with strobe: d = 3
    c2.sample(); d = 0; c2.sample();
    show("3");                      // late 3/4 (0, 1, 3)
    #1 show("4");                   // no sample in the Postponed region
    F(1); F(2); F(1);
    r = cg1.get_inst_coverage(covered, total);
    // x: auto[0:67108863] of 64 bins; a: 2 of 2; the cross: 2 of 128
    $display("p_cg: %0.4f %0d/%0d", r, covered, total);
  end
endmodule
