// A static task called by several processes (13.3.1, 13.3.2): the calls
// share its variables, also its input formal; the variables of a for
// loop are automatic (12.7.1), so each call has its own.
// Expected:
// - t(1) starts at time 0 and prints a at time 2, after t(2) has started
//   at time 1 and set the shared formal a to 2: both print a=2;
// - tl is called twice at time 10 (fork); each call counts its own loop
//   variable i: 0, 1, 2 at the times 11, 12, 13, twice each; the variable
//   n of the module counts the iterations of both: 6 after the join.
module static_task;
  task t(input int a);
    #2 $display("%0t: t a=%0d", $time, a);
  endtask
  int n;
  task tl();
    for (int i = 0; i < 3; i++) #1 begin
      n++;
      $display("%0t: tl i=%0d", $time, i);
    end
  endtask
  initial t(1);
  initial #1 t(2);
  initial #10 begin
    fork tl(); tl(); join
    $display("%0t: n=%0d", $time, n);
  end
endmodule
