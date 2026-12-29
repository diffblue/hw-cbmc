// Covergroups (19.7.1, 19.9, 19.11.3): the coverage of a type with
// type_option.merge_instances, option.get_inst_coverage, the weights of
// the type options and $get_coverage.
module top;
  logic [1:0] v;

  // merged: the bins of the same name of all instances are one bin
  covergroup merged with function sample();
    type_option.merge_instances = 1;
    option.get_inst_coverage = 1;
    cv : coverpoint v { bins b[] = {[0:3]}; type_option.weight = 3; }
    cw : coverpoint v { bins lo = {[0:1]}; bins hi = {[2:3]}; }
  endgroup

  // not merged: the type coverage is the average of the instances
  covergroup plain with function sample();
    type_option.weight = 3;
    cv : coverpoint v { bins b[] = {[0:3]}; }
  endgroup

  // merged, but the coverage of an instance is not tracked
  // (option.get_inst_coverage = 0): get_inst_coverage() is get_coverage()
  covergroup untracked with function sample();
    type_option.merge_instances = 1;
    cv : coverpoint v { bins b[] = {[0:3]}; }
  endgroup

  merged m1 = new, m2 = new;
  plain p1 = new, p2 = new;
  untracked u1 = new, u2 = new;
  int cov, tot;
  real r;

  initial begin
    // no samples yet: nothing is covered
    $display("%0.2f %0.2f %0.2f", merged::get_coverage(), plain::get_coverage(), $get_coverage());
    v = 0; m1.sample(); p1.sample(); u1.sample();
    v = 1; m1.sample(); p1.sample(); u1.sample();
    v = 2; m2.sample(); p2.sample(); u2.sample();
    // merged: m1 has b[0], b[1], lo; m2 has b[2], hi.
    //   m1: cv 2/4, cw 1/2: (50 + 50)/2 = 50;  m2: cv 1/4, cw 1/2: 37.5
    //   type: merged cv 3/4 = 75 (weight 3), cw 2/2 = 100 (weight 1):
    //   (3*75 + 100)/4 = 81.25, with 5 of 6 bins covered
    r = m1.get_inst_coverage(cov, tot); $display("m1: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = m2.get_inst_coverage(cov, tot); $display("m2: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = m1.get_coverage(cov, tot);      $display("merged: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = m2.cv.get_coverage(cov, tot);   $display("merged cv: %0.2f%% (%0d/%0d)", r, cov, tot);
    // plain: p1 2/4 = 50, p2 1/4 = 25; type: (50 + 25)/2 = 37.5 (3/8)
    r = p1.get_inst_coverage(cov, tot); $display("p1: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = p2.get_inst_coverage(cov, tot); $display("p2: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = plain::get_coverage(cov, tot);  $display("plain: %0.2f%% (%0d/%0d)", r, cov, tot);
    // untracked: merged 3/4 = 75, also for the instances
    r = u1.get_inst_coverage(cov, tot); $display("u1: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = u2.cv.get_inst_coverage(cov, tot); $display("u2.cv: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = untracked::get_coverage(cov, tot); $display("untracked: %0.2f%% (%0d/%0d)", r, cov, tot);
    // $get_coverage (19.9): the types weighted with type_option.weight:
    // (1*81.25 + 3*37.5 + 1*75)/5 = 53.75
    $display("all: %0.2f%%", $get_coverage());
    // type options are options of the type: set for all instances
    plain::type_option.weight = 1;
    merged::cv::type_option.weight = 1;
    // merged: (75 + 100)/2 = 87.5; all: (87.5 + 37.5 + 75)/3 = 66.67
    $display("merged: %0.2f%%  all: %0.2f%%", merged::get_coverage(), $get_coverage());
    $display("%0d %0d %0d", m1.type_option.merge_instances, p1.type_option.merge_instances,
             m1.option.get_inst_coverage);
  end
endmodule
