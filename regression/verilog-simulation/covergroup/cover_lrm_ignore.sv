// Covergroups: excluded and illegal values and transitions (19.5.5,
// 19.5.6).
module top;
  bit [3:0] a;

  // 19.5.5: the ignored values are removed from the other bins, after
  // the distribution of the values: arr[2] has <0,1,2,3,4> and
  // <5,6,7,8,9>, then 7 and 8 are removed.  An ignored value has no
  // effect on a transition that includes the value: (6 => 7) is a bin.
  covergroup cg23 with function sample();
    cv : coverpoint a
    {
      ignore_bins ignore_vals = {7,8};
      ignore_bins ignore_trans = (1=>3=>5);
      bins arr[2] = {[0:9]};
      bins only78 = {7, 8};             // no value left: not a bin
      bins t67 = (6 => 7);
      // a sequence that cannot be matched without also matching an
      // ignored sequence is removed: 0=>1=>3=>5=>6 has 1=>3=>5
      bins long = (0 => 1 => 3 => 5 => 6);
      // of the sequences 1=>3=>5 and 2=>3=>5, the first is removed
      bins some = (1, 2 => 3 => 5);
      // 1 ... 3 => 5: a match that has 1=>3=>5 is not a hit; 1=>2=>3=>5
      // is one
      bins go = (1 => 3 [-> 1] => 5);
    }
  endgroup

  // 19.5.5: "the ignored sequence 2=>3 would remove the covered sequence
  // 1=>2=>3=>4"; here it removes the only bin of the coverpoint, which
  // then does not contribute to the coverage of the covergroup (19.11.1)
  covergroup rm with function sample();
    cw : coverpoint a { ignore_bins i = (2 => 3); bins s = (1 => 2 => 3 => 4); }
    cx : coverpoint a { bins lo = {[0:7]}; }
  endgroup

  cg23 g = new;
  rm h = new;
  int cov, tot;
  real r;

  task automatic run(bit [3:0] vals[$]);
    foreach (vals[i]) begin a = vals[i]; g.sample(); h.sample(); end
  endtask

  initial begin
    r = g.get_inst_coverage(cov, tot);
    $display("cg23: %0d bins", tot);          // arr[0], arr[1], t67, some, go
    r = h.cw.get_inst_coverage(cov, tot);
    $display("cw: %0.1f %0d/%0d", r, cov, tot);   // no bins: 0.0 0/0
    run('{7, 8});                 // ignored values: no bin of the array
    run('{6, 7});                 // t67; 6: arr[1]
    run('{0, 1, 3, 5, 6});        // 1=>3=>5 is ignored: not some, not go
    run('{2, 3, 5});              // some
    run('{1, 2, 3, 5});           // go (1, then 2, then 3=>5); some (2=>3=>5)
    run('{1, 2, 3, 4});           // 2=>3 is ignored in rm
    r = h.get_inst_coverage(cov, tot);
    $display("rm: %0.1f %0d/%0d", r, cov, tot);   // cx only: 100.0 1/1
  end
endmodule
