// Covergroups: the examples of automatic bins (19.3, 19.5.3, 19.11.1,
// 19.11.3).
module top;
  bit clk;
  enum { red, green, blue } color;
  bit [2:0] m3, b;
  logic [1:0] l;
  bit [7:0] a;

  // 19.3: an enum coverpoint has a bin for each value of the type:
  // auto[red], auto[green], auto[blue].
  covergroup g1 @(posedge clk);
    c: coverpoint color;
  endgroup

  // 19.5.3: M = 3 and N = auto_bin_max = 3: the eight values are
  // distributed as <0:1>, <2:3>, <4,5,6,7>; a sampled value with x or z
  // is in no automatic bin.
  covergroup g3 @(posedge clk);
    coverpoint m3 { option.auto_bin_max = 3; }
    coverpoint l;
  endgroup

  // 19.11.1: 4 automatic bins auto[0:1], auto[2:3], auto[4:5], auto[6:7];
  // without the ignored values 0, 1, 5, 6: auto[0:1] has no value and
  // does not contribute; auto[4:5] has 4 and auto[6:7] has 7.
  covergroup ct @(posedge clk);
    coverpoint b {
      option.auto_bin_max = 4;
      ignore_bins ig = { [0:1], [5:6] };
    }
  endgroup

  // 19.11.3: auto[0:3] ... auto[252:255] (64 bins) and auto[0:7] ...
  // auto[248:255] (32 bins): the ignored value 3 has no effect on the
  // names; no name is in both instances, so the type has 96 bins.
  covergroup ga ( int abm) @(posedge clk);
    type_option.merge_instances = 1;
    option.auto_bin_max = abm;
    coverpoint a { ignore_bins i = {3}; }
  endgroup

  g1 c1 = new;
  g3 c3 = new;
  ct c4 = new;
  ga gv1 = new (64);
  ga gv2 = new (32);
  int cov, tot;
  real r;

  task automatic tick; #1 clk = 1; #1 clk = 0; endtask

  initial begin
    r = ga::get_coverage(cov, tot);
    $display("ga: %0d bins", tot);                    // 96
    color = green; m3 = 1; l = 2'b1x; b = 0; a = 3; tick;
    color = blue;  m3 = 7; l = 2'b10; b = 5; a = 4; tick;
    color = blue;  m3 = 4; l = 2'bzz; b = 4; a = 255; tick;
    r = c4.get_inst_coverage(cov, tot);
    $display("ct: %0.2f %0d/%0d", r, cov, tot);       // auto[4:5] of 3 bins: 33.33
    r = ga::get_coverage(cov, tot);
    // gv1: auto[4:7], auto[252:255]; gv2: auto[0:7], auto[248:255]: 4/96
    $display("ga: %0.4f %0d/%0d", r, cov, tot);
  end
endmodule
