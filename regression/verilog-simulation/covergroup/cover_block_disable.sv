// Block event expressions (19.3): the end of a named block or task that
// is disabled (9.6.2) is not an event, also when it is disabled by
// another process or with an enclosing block.  A jump statement (12.8)
// that leaves the block or task, `return`, `break` or `continue`, is
// its end: it is not disabled (the reading of simulation/README.md).
module top;
  int step = 0, i;

  function int trace(string what, int v);
    $display("%0t %s: %0d", $time, what, v);
    return v;
  endfunction

  covergroup cg_bb @@(begin body);
    s : coverpoint trace("begin body", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_be @@(end body);
    s : coverpoint trace("end body", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_tb @@(begin tk);
    s : coverpoint trace("begin tk", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_te @@(end tk);
    s : coverpoint trace("end tk", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_sb @@(begin slow);
    s : coverpoint trace("begin slow", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_se @@(end slow);
    s : coverpoint trace("end slow", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_ib @@(begin outer.inner);
    s : coverpoint trace("begin inner", step) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_ie @@(end outer.inner or end outer);
    s : coverpoint trace("end inner or outer", step) { bins v[] = {[0:15]}; }
  endgroup

  cg_bb bb = new;
  cg_be be = new;
  cg_tb tb = new;
  cg_te te = new;
  cg_sb sb = new;
  cg_se se = new;
  cg_ib ib = new;
  cg_ie ie = new;

  // tk(0): begin samples 4, step = 6, end samples 6
  // tk(1): begin 6, step = 7, disabled: no end
  // tk(2): begin 7, step = 8, return: end samples 8
  task tk(input int mode);
    step = step + 1;
    if (mode == 1) disable tk;
    if (mode == 2) return;
    step = step + 1;
  endtask

  initial begin
    // i = 0: begin 0, step = 1, end 1
    // i = 1: begin 1, step = 2, disabled (the next iteration, 9.6.2): no end
    // i = 2: begin 2, step = 3, continue: end 3
    // i = 3: begin 3, step = 4, break: end 4
    for (i = 0; i < 5; i++) begin : body
      step = step + 1;
      if (i == 1) disable body;
      if (i == 2) continue;
      if (i == 3) break;
    end
    tk(0);
    tk(1);
    tk(2);
    // begin slow samples 8 at time 0; slow is disabled at time 5 by the
    // other process of the fork, before its last statement: no end
    fork
      begin : slow
        #10 step = step + 100;
      end
      #5 disable slow;
    join
    // begin inner samples 8; disabling outer also ends inner: neither end
    // is an event (step stays 9)
    begin : outer
      begin : inner
        step = step + 1;
        disable outer;
      end
      step = step + 100;
    end
    // the values of 16 bins that were sampled:
    // begin body 0, 1, 2, 3: 25%; end body 1, 3, 4: 18.75%;
    // begin tk 4, 6, 7: 18.75%; end tk 6, 8: 12.5%;
    // begin slow 8: 6.25%; end slow: 0%; begin inner 8: 6.25%;
    // end inner or outer: 0%
    $display("body %0.2f %0.2f, tk %0.2f %0.2f, slow %0.2f %0.2f, inner %0.2f %0.2f, step %0d",
             bb.get_inst_coverage(), be.get_inst_coverage(), tb.get_inst_coverage(),
             te.get_inst_coverage(), sb.get_inst_coverage(), se.get_inst_coverage(),
             ib.get_inst_coverage(), ie.get_inst_coverage(), step);
  end
endmodule
