// kill, disable fork and wait fork (1800-2017 9.6.1, 9.6.3, 9.7)
module main;
  process p, q, r;

  class C;
    process proc;
    task run;
      proc = process::self();
      forever #1;
    endtask
    function void stop;
      proc.kill();
      // not reached by a process that kills itself
      $display("%0t stopped", $time);
    endfunction
  endclass

  task automatic child_of_task;
    fork
      #1 $display("%0t child 1", $time);
      #4 $display("%0t child 2", $time);
      #6 $display("%0t child 3", $time);
    join_any
    $display("%0t disable", $time);
    disable fork;
  endtask

  C c = new;

  initial begin
    // with its subprocesses, also those of a process that has ended
    fork
      begin
        p = process::self();
        fork
          begin q = process::self(); #5 $display("not reached"); end
          begin
            fork
              begin r = process::self(); #5 $display("not reached"); end
            join_none
          end
        join_none
        #3 $display("not reached");
      end
    join_none
    #1 p.kill();
    $display("%0t %s %s %s", $time, p.status().name(), q.status().name(), r.status().name());
    p.await();

    // a killed process counts as ended for join and wait fork
    fork
      begin p = process::self(); #10; end
      #2;
      #1 p.kill();
    join
    $display("%0t join", $time);
    fork
      begin q = process::self(); #10; end
    join_none
    fork
      #1 q.kill();
    join_none
    wait fork;
    $display("%0t wait fork", $time);

    // a process kills itself
    fork
      begin
        p = process::self();
        p.kill();
        $display("not reached");
      end
      begin c.run(); end
      #2 c.stop();
    join
    $display("%0t %s", $time, p.status().name());
    fork
      begin c.proc = process::self(); c.stop(); $display("not reached"); end
    join
    $display("%0t %s", $time, c.proc.status().name());

    // wait fork waits for the immediate subprocesses only
    fork
      #1 $display("%0t first", $time);
      begin
        fork #5 $display("%0t grandchild", $time); join_none
        #2 $display("%0t second", $time);
      end
    join_none
    wait fork;
    $display("%0t wait fork", $time);
    // without subprocesses that are running
    wait fork;
    disable fork;
    $display("%0t disable fork", $time);

    // disable fork ends the subprocesses of the process that calls the task
    fork
      #20 $display("%0t not a child of the task", $time);
    join_none
    fork child_of_task(); join
    wait fork;
    $display("%0t end", $time);
  end
endmodule
