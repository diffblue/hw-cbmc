// a final procedure cannot call a task (9.2.3, 13.4.4)
module m;
  task t;
    $display("t");
  endtask
  final t();
endmodule
