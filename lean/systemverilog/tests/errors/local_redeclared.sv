// a name may be declared once in each scope: the task's own scope (6.21)
module top;
  integer k;
  task t(input integer d);
    integer k;
    integer k;
  endtask
endmodule
