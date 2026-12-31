// The nonblocking event trigger ->> (1800-2017 15.5.1) of events that are
// members of objects, formals of subroutines and automatic variables.

class C;
  event e;
  function void fire(); ->> e; endfunction
  task fire_after(int d); ->> #d e; endtask
endclass

module main;
  C x, y, h;
  event e, ev, done;
  bit start = 0;
  int n = 0;

  initial begin
    x = new;
    y = new;
    fork
      forever begin @(x.e); $display("%0t: x.e", $time); end
      forever begin @(y.e); $display("%0t: y.e", $time); end
    join_none
  end
  always @e $display("%0t: e", $time);
  always @done $display("%0t: done", $time);

  // a trigger does not read the event: this procedure runs at time 0 and
  // for each change of `start`
  function automatic void count(); n++; endfunction
  always_comb begin
    if (start) ->> done;
    count();
  end

  task automatic trigger_ref(ref event r);
    ->> #1 r;
  endtask

  // the automatic event is triggered after the end of its scope; the
  // variables of other subroutines are not affected
  task automatic local_event();
    event l;
    ->> #1 l;
  endtask

  task automatic local_var();
    int v = 7;
    #2 $display("%0t: v=%0d", $time, v);
  endtask

  task automatic wait_local();
    event l;
    ->> #1 l;
    @l $display("%0t: l", $time);
  endtask

  initial begin
    // the object is the one of the time at which the statement is executed
    #1 h = x;
    ->> h.e;
    h = y;
    #1 ->> @(ev) h.e;
    h = x;
    #1 -> ev;
    #1 x.fire();
    #1 y.fire_after(1);
    #5 trigger_ref(e);
    #5 local_event();
    local_var();
    wait_local();
    #2 start = 1;
    #1 -> done;
    #1 $display("n=%0d", n);
    $finish;
  end
endmodule
