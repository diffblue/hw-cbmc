// Block event expressions (19.3) of tasks and functions: begin is
// immediately before the first statement, with the arguments bound; end
// immediately after the last statement, also when it is a `return`,
// before the output arguments are copied to the caller.  The end of a
// task with timing controls is at a later time than its begin.
module top;
  int x = 0, r1 = 0, r2 = 0, last = 0, r;

  function int trace(string what, int v);
    $display("%0t %s: %0d", $time, what, v);
    return v;
  endfunction

  // an automatic task with timing controls, called by two processes
  task automatic wait_add(input int d, input int k, output int res);
    #d x = x + k;
    #1 res = x;
  endtask

  // a static function: its formal n is a static variable (13.3.1),
  // f.n (23.6)
  function int f(int n);
    last = n * 2;
    if (n > 4) return n;
    return n + 1;
  endfunction

  covergroup cg_task @@(begin wait_add or end wait_add);
    cx : coverpoint trace("wait_add: x", x) { bins v[] = {[0:3]}; }
    cr : coverpoint trace("wait_add: r1 + r2", r1 + r2) { bins v[] = {[0:3]}; }
  endgroup
  covergroup cg_fbegin @@(begin f);
    cn : coverpoint trace("begin f: f.n", f.n) { bins v[] = {[0:7]}; }
    cl : coverpoint trace("begin f: last", last) { bins v[] = {[0:15]}; }
  endgroup
  covergroup cg_fend @@(end f);
    cl : coverpoint trace("end f: last", last) { bins v[] = {[0:15]}; }
  endgroup

  cg_task it = new;
  cg_fbegin ifb = new;
  cg_fend ife = new;

  initial begin
    // time 0: two begins, x = 0, r1 + r2 = 0
    // time 1: the second call adds 2; time 2: its res = 2 is copied to r2
    //   after its end, which samples x = 2, r1 + r2 = 0
    // time 3: the first call adds 1; time 4: its end samples x = 3,
    //   r1 + r2 = 2, then r1 = 3
    fork
      wait_add(3, 1, r1);
      wait_add(1, 2, r2);
    join
    // f(3): begin samples n = 3, last = 0; last = 6, returns 4; end 6
    // f(5): begin n = 5, last 6; last = 10, returns 5 (the first return);
    //   end 10; r = 4 + 5 = 9
    r = f(3) + f(5);
    // cg_task: x 0, 0, 2, 3: 3/4 bins; r1 + r2 0, 0, 0, 2: 2/4 bins: 62.5%
    // cg_fbegin: n 3, 5: 2/8; last 0, 6: 2/16: 18.75%
    // cg_fend: last 6, 10: 2/16: 12.5%
    $display("%0t r1 %0d r2 %0d r %0d: %0.2f %0.2f %0.2f", $time, r1, r2, r,
             it.get_inst_coverage(), ifb.get_inst_coverage(), ife.get_inst_coverage());
  end
endmodule
