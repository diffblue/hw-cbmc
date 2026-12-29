// Covergroups: the members of option and type_option with their default
// values (Table 19-1 and Table 19-3 of 19.7 and 19.7.1; the structures
// of 19.10), and the options that can be assigned procedurally (19.7,
// 19.7.1).
module top;
  bit [1:0] a, b;
  covergroup cg with function sample();
    ca : coverpoint a;
    x : cross ca, b;
  endgroup
  cg g = new, h = new;
  initial begin
    // covergroup: weight 1, goal 100, comment "", at_least 1,
    // auto_bin_max 64, cross_num_print_missing 0, detect_overlap 0,
    // per_instance 0, get_inst_coverage 0
    $display("%0d %0d '%s' %0d %0d %0d %0d %0d %0d", g.option.weight, g.option.goal,
             g.option.comment, g.option.at_least, g.option.auto_bin_max,
             g.option.cross_num_print_missing, g.option.detect_overlap, g.option.per_instance,
             g.option.get_inst_coverage);
    // coverpoint: weight, goal, comment, at_least, auto_bin_max, detect_overlap
    $display("%0d %0d '%s' %0d %0d %0d", g.ca.option.weight, g.ca.option.goal,
             g.ca.option.comment, g.ca.option.at_least, g.ca.option.auto_bin_max,
             g.ca.option.detect_overlap);
    // cross: weight, goal, comment, at_least, cross_num_print_missing
    $display("%0d %0d '%s' %0d %0d", g.x.option.weight, g.x.option.goal, g.x.option.comment,
             g.x.option.at_least, g.x.option.cross_num_print_missing);
    // type options of the covergroup: weight 1, goal 100, comment "",
    // strobe 0, merge_instances 0, distribute_first 0
    $display("%0d %0d '%s' %0d %0d %0d", cg::type_option.weight, cg::type_option.goal,
             cg::type_option.comment, cg::type_option.strobe, cg::type_option.merge_instances,
             cg::type_option.distribute_first);
    // type options of a coverpoint and of a cross: weight, goal, comment
    $display("%0d %0d '%s' %0d %0d '%s'", cg::ca::type_option.weight, cg::ca::type_option.goal,
             cg::ca::type_option.comment, cg::x::type_option.weight, cg::x::type_option.goal,
             cg::x::type_option.comment);
    // a unique name for each instance
    $display("%s %s", g.option.name, h.option.name);
    a = 1; g.sample(); a = 2; h.sample();
    // each instance: ca 1/4, b 1/4, x 1/16: (25 + 25 + 6.25)/3 = 18.75;
    // the type is the average of the instances (19.11.3)
    $display("%0.2f", cg::get_coverage());
    // 19.7.1: type options other than strobe can be assigned at any time.
    // The merged bins: ca auto[1], auto[2] 2/4; b auto[0] 1/4; x 2/16:
    // (50 + 25 + 12.5)/3 = 29.17
    cg::type_option.merge_instances = 1;
    $display("%0.2f", cg::get_coverage());
    // 19.7: the options other than per_instance, get_inst_coverage,
    // auto_bin_max and detect_overlap can be assigned through a handle
    g.option.name = "g";
    g.option.weight = 2;
    g.option.goal = 50;
    g.option.comment = "inst";
    g.option.at_least = 3;
    g.option.cross_num_print_missing = 1;
    g.ca.option.comment = "c";
    g.x.option.goal = 20;
    cg::ca::type_option.goal = 10;
    cg::x::type_option.comment = "t";
    $display("%s %0d %0d %s %0d %0d %s %0d %0d %s", g.option.name, g.option.weight,
             g.option.goal, g.option.comment, g.option.at_least,
             g.option.cross_num_print_missing, g.ca.option.comment, g.x.option.goal,
             h.ca.type_option.goal, h.x.type_option.comment);
  end
endmodule
