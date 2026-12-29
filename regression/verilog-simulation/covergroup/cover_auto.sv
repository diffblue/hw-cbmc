// Covergroups (19.5.3, 19.5, 19.5.4, 19.5.5, 19.5.7): automatic bins,
// default bins, ignored bins, wildcard bins and 4-state values.
module top;
  typedef enum {RED, GREEN, BLUE} color_t;
  logic [1:0] s;       // 4 values
  logic [7:0] w;       // 256 values
  logic signed [2:0] t;
  color_t c;
  logic [3:0] x;

  covergroup cg with function sample();
    // 19.5.3: 2^2 = 4 values <= auto_bin_max (64): a bin for each value.
    cs : coverpoint s;
    // 256 values > auto_bin_max = 4: 4 bins of 64 values each,
    // auto[0:63], auto[64:127], auto[128:191], auto[192:255].
    cw : coverpoint w { option.auto_bin_max = 4; }
    // 8 values, auto_bin_max = 3: 8/3 = 2 values per bin, the last bin has
    // the remaining ones: [-4:-3], [-2:-1], [0:3].
    ct : coverpoint t { option.auto_bin_max = 3; }
    // an enum: a bin for each named value (3 bins).
    cc : coverpoint c;
    // 19.5, 19.5.5: default bins and ignored bins do not count; the
    // ignored value 3 is removed from 'low' = {0,1,2}; 'gone' = {3} has no
    // value left and is not a bin.
    // 19.5.4: the wildcard bin w8 has the values 8..11 (4'b10??).
    // 19.5.7 b) 3): x1 is not a wildcard bin: its value with an x bit
    // gets a warning and is not a value of the bin, which has no value
    // and is not a bin.  The bins are low and w8 (2 bins).
    cx : coverpoint x {
      bins low = {[0:3]};
      bins gone = {3};
      ignore_bins ig = {3, 4};
      wildcard bins w8 = {4'b10??};
      bins x1 = {4'b111x};
      bins others = default;
    }
  endgroup

  cg g = new;
  int cov, tot;
  real r;

  task show(string what);
    $display("%s: %0.2f%%", what, g.get_inst_coverage());
    r = g.cs.get_inst_coverage(cov, tot); $display("  cs: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.cw.get_inst_coverage(cov, tot); $display("  cw: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.ct.get_inst_coverage(cov, tot); $display("  ct: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.cc.get_inst_coverage(cov, tot); $display("  cc: %0.2f%% (%0d/%0d)", r, cov, tot);
    r = g.cx.get_inst_coverage(cov, tot); $display("  cx: %0.2f%% (%0d/%0d)", r, cov, tot);
  endtask

  initial begin
    // s = x: a value with x bits is in no automatic bin (19.5.3)
    s = 2'bxx; w = 0; t = -4; c = RED; x = 3;
    g.sample();
    // cs 0/4; cw auto[0:63] 1/4; ct [-4:-3] 1/3; cc RED 1/3;
    // cx: 3 is ignored: 0/2.  (0 + 25 + 33.33 + 33.33 + 0)/5 = 18.33
    show("1");
    s = 1; w = 64; t = -1; c = BLUE; x = 4'b1010;
    g.sample();
    // cs 1/4; cw 2/4; ct 2/3; cc 2/3; cx w8 1/2: (25+50+66.67+66.67+50)/5 = 51.67
    show("2");
    s = 3; w = 255; t = 3; c = BLUE; x = 4'b111x;
    g.sample();
    // cs 2/4; cw 3/4; ct 3/3; cc 2/3; cx: 4'b111x is in no bin but the
    // default bin, 1/2: (50+75+100+66.67+50)/5 = 68.33
    show("3");
    // x = 4'b10x0 is in the default bin only: a sampled value with x bits
    // is in no wildcard bin (19.5.4); x = 12 is in the default bin, x = 2
    // in low
    x = 4'b10x0; g.sample();
    x = 12; g.sample();
    x = 2; g.sample();
    // cs 2/4; cw 3/4; ct 3/3; cc 2/3; cx 2/2: (50+75+100+66.67+100)/5 = 78.33
    show("4");
  end
endmodule
