// The argument of $stop and $finish selects the diagnostic messages
// (20.2, Table 20-2): with 0, none.  The argument is evaluated (the call
// of f), and it does not set the exit code.  The statement after $stop
// and the second process do not run.
module top;
  int k = 0;
  function int f();
    k++;
    return 0;
  endfunction
  initial begin
    #3 $display("before $stop");
    $stop(f());
    $display("not reached");
  end
  initial #5 $finish;
  final $display("k = %0d", k);
endmodule
