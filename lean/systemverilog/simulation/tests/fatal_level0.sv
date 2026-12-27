// The finish number of $fatal is passed to the implicit call of $finish
// (20.10): with 0, $fatal prints its message but no diagnostic messages
// of $finish (20.2, Table 20-2).  A string literal as the first argument
// starts the message (a finish number of 1).
module top;
  initial begin
    #4 $display("before $fatal");
    $fatal(0, "stop at %0d", 4);
    $display("not reached");
  end
  initial #6 $fatal("not reached either");
endmodule
