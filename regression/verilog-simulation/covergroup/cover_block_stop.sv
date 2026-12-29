// Block event expressions (19.3): an instance samples at each trigger
// that happens while it exists and is started (19.8): a stopped
// instance does not sample, and an instance constructed while the named
// block executes samples at its end.
module top;
  int a = 0;

  function int trace(string what, int v);
    $display("%0t %s: %0d", $time, what, v);
    return v;
  endfunction

  covergroup cg (string nm) @@(begin run.blk or end run.blk);
    ca : coverpoint trace(nm, a) { bins b[] = {[0:7]}; }
  endgroup
  cg c1 = new("c1");
  cg c2;

  task run(int v);
    begin : blk
      a = v;
      if (v == 1) c2 = new("c2");
      a = v + 1;
    end
  endtask

  initial begin
    // begin: c1 samples 0; end: c1 1
    run(0);
    // begin: c1 1; c2 is constructed in blk; end: c1 2, c2 2
    run(1);
    // c1 is stopped; begin: c2 2; end: c2 4
    c1.stop();
    run(3);
    // c2 is stopped; begin: c1 4; end: c1 6
    c1.start();
    c2.stop();
    run(5);
    // c1: 0, 1, 1, 2, 4, 6: 5/8 bins, 62.5%; c2: 2, 2, 4: 2/8, 25%
    $display("c1 %0.2f c2 %0.2f", c1.get_inst_coverage(), c2.get_inst_coverage());
  end
endmodule
