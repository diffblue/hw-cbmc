// 3.13, 35.5.4: an imported function and a task of the same module
module top;
  import "DPI-C" function void t();
  task t; endtask
endmodule
