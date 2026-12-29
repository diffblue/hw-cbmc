// Block event expressions (19.3): a covergroup with @@(begin X) is
// sampled immediately before the named block X executes its first
// statement, one with @@(end X) immediately after X executes its last
// statement, each time X is executed.  The coverpoints call `trace`,
// which prints the value that is sampled.
module top;
  logic clk = 0;
  int a = 0, b = 0, c = 0, i;

  function int trace(string what, int v);
    $display("%0t %s: %0d", $time, what, v);
    return v;
  endfunction

  // X assigns the coverpoint variable: begin samples the old value, end
  // the new one
  covergroup cg_begin @@(begin blk);
    va : coverpoint trace("begin blk", a) { bins v[] = {[0:3]}; }
  endgroup
  covergroup cg_end @@(end blk);
    va : coverpoint trace("end blk", a) { bins v[] = {[0:3]}; }
  endgroup
  // `or`: one sample per trigger, at the begin and at the end
  covergroup cg_both @@(begin blk or end blk);
    va : coverpoint trace("begin or end blk", a) { bins v[] = {[0:3]}; }
  endgroup
  // the same event twice: still one sample per trigger
  covergroup cg_twice @@(begin blk or begin blk);
    va : coverpoint a { bins v[] = {[0:3]}; }
  endgroup
  // a named block of an always procedure, and a block nested in it
  covergroup cg_always @@(end ablk or begin ablk.inner);
    vb : coverpoint trace("ablk", b) { bins v[] = {[0:7]}; }
  endgroup
  // a named block of a generate block, reached hierarchically
  covergroup cg_gen @@(end g[1].gblk);
    vc : coverpoint trace("end g[1].gblk", c) { bins v[] = {[0:7]}; }
  endgroup

  // constructed before the processes start (6.8)
  cg_begin i1 = new;
  cg_end i2 = new;
  cg_both i3 = new;
  cg_twice i4 = new;
  cg_always i5 = new;
  cg_gen i6 = new;

  // at time 0, three executions of blk:
  //   i = 0: begin samples a = 0, then a = 1, end samples 1
  //   i = 1: begin 1, end 2;  i = 2: begin 2, end 3
  // at each trigger the instances are sampled in the order of their
  // construction: begin i1, i3 (and i4), end i2, i3
  initial begin
    // without a loop variable declaration there is no implicit block
    // (12.7.1): blk is a name of the module
    for (i = 0; i < 3; i++) begin : blk
      a = a + 1;
    end
  end

  // at time 1: b = 1, begin inner samples 1, b = 3, end ablk samples 3;
  // at time 3: b = 4, begin inner 4, b = 6, end ablk 6
  always @(posedge clk) begin : ablk
    b = b + 1;
    begin : inner
      b = b + 2;
    end
  end

  // g[0] adds 0 and g[1] adds 1 to c, in either order: end g[1].gblk
  // samples 1 at time 2 and 2 at time 4
  for (genvar k = 0; k < 2; k++) begin : g
    always @(negedge clk) begin : gblk
      c = c + k;
    end
  end

  // the report (svsim --coverage):
  //   cg_begin: values 0, 1, 2 of 0..3: 75%
  //   cg_end: 1, 2, 3: 75%
  //   cg_both: 0, 1, 1, 2, 2, 3: 100%, v[1] and v[2] twice
  //   cg_twice: 0, 1, 2, once each: 75%
  //   cg_always: 1, 3, 4, 6 of 0..7: 50%
  //   cg_gen: 1, 2 of 0..7: 25%
  //   overall: (75 + 75 + 100 + 75 + 50 + 25) / 6 = 66.67%
  initial begin
    #1 clk = 1;
    #1 clk = 0;
    #1 clk = 1;
    #1 clk = 0;
  end
endmodule
