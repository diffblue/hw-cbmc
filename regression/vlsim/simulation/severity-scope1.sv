module top;
  task t; $warning("in task %0d", 3); endtask
  function int f(); $info; return 0; endfunction
  int x;
  initial begin : outer
    #2;
    begin : inner
      $info("nested");
      t();
      x = f();
    end
    $error("plain");
    $fatal(1, "bye");
  end
endmodule
