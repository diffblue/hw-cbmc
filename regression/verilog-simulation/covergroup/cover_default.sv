// Covergroups: default bins (19.5, 19.5.1), option.detect_overlap,
// option.cross_num_print_missing and option.comment (19.7) in the
// coverage report (cover_default.args), with the warnings in
// cover_default.stderr.
module top;
  logic [2:0] v;
  bit [1:0] w;

  covergroup cg with function sample();
    option.comment = "an instance";
    // 19.5: a default bin catches the values that are in no other bin
    // (also those of no ignored or illegal bin, and values with x or z);
    // it does not count for the coverage and is not crossed.
    // 19.5.1: d[] has a bin for each such value that is sampled.
    cv : coverpoint v {
      bins lo = {[0:1]};
      ignore_bins ig = {2};
      bins d[] = default;
    }
    // d[2] = default: the values of the type that are in no other bin (2
    // to 7), distributed as in 19.5.1: <2,3,4>, <5,6,7>
    cn : coverpoint v {
      bins lo = {[0:1]};
      bins d[2] = default;
    }
    // only a default bin: no bins that count; the coverpoint does not
    // contribute (19.11.1)
    co : coverpoint v { bins all = default; }
    // 19.7: a warning for each two bins with a common value (a and b: 2;
    // a and e[0] = <0,1>; a and e[1] = <2,1>; b and e[1]: 2; the bins
    // e[0] and e[1] of the array: 1) and for two transition bins with a
    // common transition (t1, t2: 1 => 2)
    cw : coverpoint w {
      option.detect_overlap = 1;
      option.comment = "overlapping bins";
      bins a = {[0:2]};
      bins b = {[2:3]};
      bins e[2] = {0, 1, 2, 1};
      bins t1 = (0, 1 => 2);
      bins t2 = (1 => 2, 3);
      bins t3 = (2 => 1);
    }
    // 19.7: the first two cross products that are not covered are
    // printed
    x : cross cv, cw { option.cross_num_print_missing = 2; }
  endgroup

  cg g = new;
  int covered, total;
  real r;

  initial begin
    v = 0; w = 0; g.sample();
    v = 2; w = 1; g.sample();       // ignored: not in d
    v = 5; w = 2; g.sample();       // d[5]; cn.d[1]
    v = 5; w = 3; g.sample();
    v = 3'b1x0; g.sample();         // d['b1x0]: a value with x is in no
                                    // other bin; it is no value of cn.d[n]
    v = 3; g.sample();              // d[3]; cn.d[0]
    r = g.cv.get_inst_coverage(covered, total);
    $display("cv: %0.0f %0d/%0d", r, covered, total);     // lo: 100 1/1
    r = g.co.get_inst_coverage(covered, total);
    $display("co: %0.0f %0d/%0d", r, covered, total);     // 0 0/0
  end
endmodule
