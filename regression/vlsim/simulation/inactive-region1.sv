// An explicit #0 delay suspends the process and schedules it in the
// Inactive region of the current time slot (1800-2017 4.4.2.3), i.e., after
// all events in the Active region have been executed.
module top;
  initial begin
    $display("a1");
    #0 $display("a2");
  end
  initial begin
    $display("b1");
    #0 $display("b2");
  end
  initial $display("c1");
endmodule
