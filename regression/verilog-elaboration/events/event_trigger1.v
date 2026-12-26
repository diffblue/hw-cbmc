module main;

  // IEEE 1364-2005 9.7.3 event trigger
  event done;

  task trigger_done;
    -> done;
  endtask

endmodule
