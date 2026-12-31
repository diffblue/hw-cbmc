// The class process: self, status, await, suspend, resume (1800-2017 9.7)
module main;
  event go;
  int x = 0, r;
  process p, q, main_p, none = null;

  // outside of a process, there is no object
  process early = process::self();

  task automatic show(string s, process h);
    process::state st = h.status();
    $display("%0t %s: %s", $time, s, st.name());
  endtask

  // a method of the class is called at any depth
  function automatic process current();
    return process::self();
  endfunction

  task automatic child(output process h);
    h = process::self();
    #3 $display("%0t child", $time);
  endtask

  initial begin
    $display("early %0d", early == null);
    main_p = process::self();
    $display("same %0d", main_p == process::self() && main_p == current());
    show("main", main_p);
    fork
      begin p = process::self(); #5; end
    join_none
    #0;
    show("p", p);
    $display("other %0d", p != main_p);
    p.await();
    show("p", p);
    // the end of a process that has ended
    p.await();

    // suspended during a delay that expires
    fork
      begin p = process::self(); #2 $display("%0t delay done", $time); end
    join_none
    #1 p.suspend();
    show("p", p);
    #4 $display("%0t resume", $time);
    p.resume();
    p.await();

    // suspended during a delay that does not
    fork
      begin p = process::self(); #4 $display("%0t delay done", $time); end
    join_none
    #1 p.suspend();
    #1 p.resume();
    show("p", p);
    p.await();

    // events while the process is suspended are lost
    fork
      begin p = process::self(); @go $display("%0t event", $time); end
      begin q = process::self(); wait(x == 1) $display("%0t condition", $time); end
    join_none
    #1 p.suspend(); q.suspend();
    -> go; x = 1;
    #1 p.resume(); q.resume();
    #1 show("p", p); show("q", q);
    -> go;
    #1 show("p", p);

    // a process suspends itself
    fork
      begin
        p = process::self();
        $display("%0t before", $time);
        p.suspend();
        $display("%0t after", $time);
      end
    join_none
    #2 show("p", p);
    p.resume();
    #1 show("p", p);

    // a suspended child delays the join of its parent
    fork
      begin
        fork
          begin p = process::self(); #1; end
          #2;
        join
        $display("%0t joined", $time);
      end
      begin #1 p.suspend(); #4 p.resume(); end
    join

    // an argument that is a process
    begin
      process h;
      child(h);
      $display("arg %0d", h == main_p);
    end

    // the state of the process is not changed by suspend after its end
    p.suspend();
    show("p", p);
    p.kill();
    show("p", p);
  end
endmodule
