// Covergroups: the examples of options of 19.7 and 19.7.1.
module top;
  bit clk;
  bit [7:0] a_var;
  bit [1:0] b_var;

  // 19.7.1: the coverage of an instance of g1 is
  //   ((instance coverage of a) * 2 + (instance coverage of b) * w) / (2 + w),
  // the coverage of the type g1 is
  //   ((merge of a) * 3 + (merge of b) * 5) / (3 + 5).
  covergroup g1 (int w, string instComment) @(posedge clk) ;
    // track coverage information for each instance of g1 in addition
    // to the cumulative coverage information for covergroup type g1
    option.per_instance = 1;
    type_option.comment = "Coverage model for features x and y";
    type_option.strobe = 1;           // sample at the end of the time slot
    // compute type coverage as the merge of all instances
    type_option.merge_instances = 1;
    // comment for each instance of this covergroup
    option.comment = instComment;
    option.get_inst_coverage = 1;
    a : coverpoint a_var
    {
      // Create 128 automatic bins for coverpoint "a" of each instance of g1
      option.auto_bin_max = 128;
      // Use weight 2 to compute the coverage of each instance
      option.weight = 2;
      // Use weight 3 to compute the cumulative (type) coverage for g1
      type_option.weight = 3;
    }
    b : coverpoint b_var
    {
      // Use weight w to compute the coverage of each instance
      option.weight = w;
      // Use weight 5 to compute the cumulative (type) coverage of g1
      type_option.weight = 5;
    }
  endgroup

  // 19.7: options assigned procedurally, and through the type
  covergroup gc (int maxA, int maxB) @(posedge clk) ;
    a : coverpoint a_var;
    b : coverpoint b_var;
  endgroup

  g1 i1 = new(6, "first");
  g1 i2 = new(0, "second");
  gc g = new (10,20);
  int covered, total;
  real r;

  initial begin
    g.option.comment = "Here is a comment set for the instance g1";
    g.a.option.weight = 3; // Set weight for coverpoint "a" of instance g1
    // Set the comment for all covergroups of type "gc"
    gc::type_option.comment = "Here is a comment for covergroup g1";
    // Set the weight for coverpoint "a" of all covergroups of type gc
    gc::a::type_option.weight = 3;
    r = i1.a.get_inst_coverage(covered, total);
    $display("%0d", total);                           // 128 automatic bins
    // one sample: a 1/128 (g1), 1/64 (gc); b 1/4
    a_var = 5; b_var = 1; #1 clk = 1; #1 clk = 0;
    // i1: (0.78125 * 2 + 25 * 6) / 8 = 18.9453
    $display("%0.4f", i1.get_inst_coverage());
    // i2: w = 0: (0.78125 * 2 + 25 * 0) / 2 = 0.7813
    $display("%0.4f", i2.get_inst_coverage());
    // type g1: (0.78125 * 3 + 25 * 5) / 8 = 15.9180
    $display("%0.4f", g1::get_coverage());
    // gc: (1.5625 * 3 + 25 * 1) / 4 = 7.4219
    $display("%0.4f %0d %s", g.get_inst_coverage(), g.a.option.weight, g.option.comment);
    $display("%0d %s", gc::a::type_option.weight, gc::type_option.comment);
  end
endmodule
