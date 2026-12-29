// Covergroups (19.5.6): an illegal bin that is hit is a run-time error
// (exit code 3, as for the other run-time errors of svsim; the message is
// in cover_illegal.stderr); its guard decides whether it is hit.
module top;
  logic [2:0] v;
  bit ok;

  covergroup cg with function sample();
    cv : coverpoint v {
      bins lo = {[0:6]};                  // 6 is illegal: lo = {0..5}
      illegal_bins bad = {6} iff (!ok);
      illegal_bins worse = {7};
    }
  endgroup

  cg g = new;

  initial begin
    ok = 1;
    v = 6; g.sample();        // the guard of 'bad' is false: no error, no bin
    $display("%0.0f", g.get_inst_coverage());     // 0
    v = 1; g.sample();
    $display("%0.0f", g.get_inst_coverage());     // 100
    v = 7; g.sample();        // the run-time error
    $display("not reached");
  end
endmodule
