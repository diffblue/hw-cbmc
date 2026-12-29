// Covergroups (19.5, 19.7.1): set expressions, signed coverpoints, the
// type of a coverpoint, values outside of the type, ignored values of
// automatic bins, and type_option.distribute_first.
module top;
  logic [3:0] a;
  logic signed [3:0] s;
  int q[$] = '{1, 3, 5};
  localparam bit [2:0] arr[2] = '{6, 7};

  // the values are distributed after the with expression is applied:
  // 0, 2, 4, 6, 8 in 3 bins: <0> <2> <4,6,8>
  covergroup dflt with function sample();
    ca : coverpoint a { bins b[3] = {[0:8]} with (item % 2 == 0); }
  endgroup

  // distribute_first (19.7.1): <0,1,2> <3,4,5> <6,7,8>, then the with
  // expression: <0,2> <4> <6,8>
  covergroup first with function sample();
    type_option.distribute_first = 1;
    ca : coverpoint a { bins b[3] = {[0:8]} with (item % 2 == 0); }
  endgroup

  // a set expression is a constant or an argument that is not a ref
  // argument (19.5)
  covergroup misc (int q[$]) with function sample();
    option.auto_bin_max = 2;       // the default of the coverpoints
    // 19.5.1.2: a bin for each element of q (1, 3, 5), and one bin {6, 7}
    cq : coverpoint a { bins e[] = q; bins both = arr; }
    // signed values: $ is -8 and 7
    cs : coverpoint s { bins neg = {[$:-1]}; bins zero = {0}; bins pos = {[1:$]}; }
    // only ignored bins: automatic bins auto[0:7], auto[8:15] without the
    // ignored values; auto[8:15] has no value left: 1 bin
    ci : coverpoint a { ignore_bins top_half = {[8:15]}; }
    // a coverpoint of the type bit [1:0]: the value is a[1:0]; 4 values in
    // auto_bin_max = 2 bins: auto[0:1], auto[2:3]
    bit [1:0] ct : coverpoint a;
    // 20 and 16..31 are not values of the coverpoint (19.5.7, with
    // warnings): big = {15}, and 'out' is not a bin
    cv : coverpoint a { bins big = {15, 20}; bins out = {[16:31]}; }
  endgroup

  dflt d = new;
  first f = new;
  misc m = new(q);
  int cov, tot;
  real r;

  task show(string what);
    r = m.get_inst_coverage(cov, tot);
    $display("%s: %0.2f%% (%0d/%0d)", what, r, cov, tot);
  endtask

  initial begin
    a = 2; d.sample(); f.sample();
    a = 0; d.sample(); f.sample();
    // dflt: b[1] and b[0]: 2/3; first: b[0] twice: 1/3
    $display("%0.2f %0.2f", d.get_inst_coverage(), f.get_inst_coverage());
    a = 4; d.sample(); f.sample();
    // dflt: b[2]: 3/3; first: b[1]: 2/3
    $display("%0.2f %0.2f", d.get_inst_coverage(), f.get_inst_coverage());

    a = 5; s = -3; m.sample();
    // cq e[5] 1/4; cs neg 1/3; ci auto[0:7] 1/1; ct (1) auto[0:1] 1/2; cv 0/1:
    // (25 + 33.33 + 100 + 50 + 0)/5 = 41.67 (4/11)
    show("1");
    a = 15; s = 0; m.sample();
    // cq 1/4; cs zero 2/3; ci (15 is ignored) 1/1; ct (3) 2/2; cv big 1/1:
    // (25 + 66.67 + 100 + 100 + 100)/5 = 78.33 (7/11)
    show("2");
    a = 7; s = 7; m.sample();
    // cq both 2/4; cs pos 3/3: (50 + 100 + 100 + 100 + 100)/5 = 90 (9/11)
    show("3");
    $display("%0d %0d", m.option.auto_bin_max, m.ct.option.auto_bin_max);   // 2 2
  end
endmodule
