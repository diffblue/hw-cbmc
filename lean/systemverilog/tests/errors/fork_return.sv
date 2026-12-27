module m;
  task t;
    fork
      #20;
      return;
    join_none
  endtask
endmodule
